use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use polar_core::sources::Source;
use polar_core::static_analysis::analyze_sources;

fn print_help() {
    println!(
        "polar-analyze - static analysis for Polar policies\n\n\
Usage:\n  polar-analyze [--json] [--help] <file.polar>...\n  cat policy.polar | polar-analyze - [--json]\n\n\
Reports provably unsatisfiable rules and unreachable `or` branches.\n\
Exit status: 0 if no findings, 1 if findings were reported, 2 for usage/read errors."
    );
}

fn collect_polar_files(directory: &Path, files: &mut Vec<PathBuf>) -> Result<(), String> {
    for entry in fs::read_dir(directory).map_err(|error| {
        format!(
            "failed to read directory {}: {}",
            directory.display(),
            error
        )
    })? {
        let entry = entry.map_err(|error| format!("failed to read directory entry: {}", error))?;
        let path = entry.path();
        if path.is_dir() {
            collect_polar_files(&path, files)?;
        } else if path.extension().and_then(|extension| extension.to_str()) == Some("polar") {
            files.push(path);
        }
    }
    Ok(())
}

fn expand_paths(paths: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for path in paths {
        let path = Path::new(path);
        if path == Path::new("-") {
            files.push(PathBuf::from("-"));
        } else if path.is_dir() {
            collect_polar_files(path, &mut files)?;
        } else {
            files.push(path.to_path_buf());
        }
    }
    Ok(files)
}

fn read_source(path: &Path) -> Result<Source, String> {
    if path == Path::new("-") {
        let mut contents = String::new();
        io::stdin()
            .read_to_string(&mut contents)
            .map_err(|error| format!("failed to read stdin: {}", error))?;
        Ok(Source::new_with_name("<stdin>", contents))
    } else {
        let contents = fs::read_to_string(path)
            .map_err(|error| format!("failed to read {}: {}", path.display(), error))?;
        Ok(Source::new_with_name(path.display().to_string(), contents))
    }
}

fn main() -> ExitCode {
    let mut as_json = false;
    let mut paths = Vec::new();

    for argument in env::args().skip(1) {
        match argument.as_str() {
            "--json" => as_json = true,
            "--help" | "-h" => {
                print_help();
                return ExitCode::SUCCESS;
            }
            _ => paths.push(argument),
        }
    }

    if paths.is_empty() {
        eprintln!("error: expected one or more .polar files (or `-` for stdin)");
        print_help();
        return ExitCode::from(2);
    }

    let expanded_paths = match expand_paths(&paths) {
        Ok(paths) => paths,
        Err(error) => {
            eprintln!("{}", error);
            return ExitCode::from(2);
        }
    };

    let mut sources = Vec::with_capacity(expanded_paths.len());
    for path in &expanded_paths {
        match read_source(path) {
            Ok(source) => sources.push(source),
            Err(error) => {
                eprintln!("{}", error);
                return ExitCode::from(2);
            }
        }
    }

    let report = analyze_sources(sources);
    if as_json {
        match report.to_json() {
            Ok(json) => println!("{}", json),
            Err(error) => {
                eprintln!("failed to serialize report: {}", error);
                return ExitCode::from(2);
            }
        }
    } else {
        print!("{}", report.render_text());
    }

    if report.has_issues() {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
