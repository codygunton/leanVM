module
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Pp
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Pp
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EndWalk
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.ProveLayer ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
public meta section
def R (fx : List Fx) (w r : List Nat) (kn : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (vr : List RegMm) (ws : List Write) (bd : List (Sym × Nat)) (cuts : List Nat) (i : Nat) :=
  IO.println <| s!"#### {i}\n" ++ showL 400 (run code jumpTargets cuts i (sS fx w r kn al vr [] ws bd)) vr
#eval R [] [] [] [] [] [] [] [] [6940, 6946] 6930
#eval R [] [] [] [] [] [] [] [] [6948, 6957, 6962] 6941
#eval R [] [] [] [] [] [] [] [] [6957, 6962] 6947
#eval R [] [] [] [] [] [] [] [] [] 6964
end
