import ProverAsm.Wave0.Cert.RelDef

/-! Timing of single relocated tables -/
namespace Wave0.Cert
open Wave0.Host
#kernel_true rx_key : all2 (fun x l => Nat.beq (NativeRustc.ElfWitness.labelKey x.1.1) l.1) (rtT.take 2) (relLit.take 2)
#kernel_true rx_size : all2 (fun (x : RTab) l => Nat.beq (sizeOf x.1.2) l.2.2) (rtT.take 2) (relLit.take 2)
#kernel_true rx_0 : chunk2 relP rtT relLit 0 1
#kernel_true rx_1 : chunk2 relP rtT relLit 1 1
#kernel_true rx_50 : chunk2 relP rtT relLit 50 1
#kernel_true rx_100 : chunk2 relP rtT relLit 100 1
end Wave0.Cert
