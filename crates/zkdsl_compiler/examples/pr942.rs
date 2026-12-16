//! Compiles (and, if it compiles, runs with no witness) each `.py` file given on the command line.
use lean_vm_core::cpu::execute;
use primitives::field::F192;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for path in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&path).unwrap();
        let name = std::path::Path::new(&path).file_stem().unwrap().to_string_lossy().into_owned();
        let ast = match zkdsl_compiler::parse(&src) {
            Ok(a) => a,
            Err(e) => {
                println!("{name}: parse error: {e}");
                continue;
            }
        };
        match std::panic::catch_unwind(|| zkdsl_compiler::compile(&ast)) {
            Err(err) => {
                let msg = err
                    .downcast::<String>()
                    .map(|m| *m)
                    .unwrap_or_else(|e| e.downcast_ref::<&str>().copied().unwrap_or_default().to_string());
                println!("{name}: rejected: {msg}");
            }
            Ok(p) => {
                let p: isa::Program = p.into();
                let run = std::panic::catch_unwind(|| execute(&p, &[], [F192::ZERO; 2]).map(|_| ()));
                println!("{name}: accepted; run with no witness: {:?}", run.map_err(|_| "panic"));
            }
        }
    }
}
