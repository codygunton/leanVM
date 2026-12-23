module

public import ProverAsm.Bus.X64.Sort.QsU.Walks
public meta import ProverAsm.Bus.X64.Sort.QsU.Walks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeLt4 ProverAsm.Bus.X64.Sort.QsU
open ProverAsm.Bus.X64.Sort.QsL (σOf)

meta def leaves (c : Cut2) : List Leaf := (run code jt cuts c.i c.S).getD []

meta def showE (nm : String) (A B : Cut2) (j : Nat) : String :=
  match (leaves A)[j]? with
  | none => s!"=== {nm}: no leaf {j}\n"
  | some lf => s!"=== {nm}\n SIG {repr (σOf B lf.S)}\n MEM {repr lf.S.mem}\n CONDS {repr lf.conds}\n"

#eval do
  IO.FS.writeFile "/home/devops/prover-fv/tmp/qsu-sig.txt" (String.join [
    showE "lp->an" lp (an false false) 3, showE "lp->pz" lp (pz false) 2, showE "m3->an" m3 (an false false) 0,
    showE "an->psl" (an false false) psl 0, showE "an->pse" (an false false) pse 1, showE "pz->psl" (pz false) psl 0,
    showE "pse->te1" pse (te1 true) 2, showE "psl->tl1" psl (tl1 true) 2,
    showE "te1->te2A" (te1 false) (te2 false) 0, showE "te2->te1A" (te2 false) (te1 false) 0,
    showE "te2->taEA" (te2 false) (taE false) 1, showE "te2->enEA" (te2 false) (enE false) 2,
    showE "tl1->tl2A" (tl1 false) (tl2 false) 0, showE "tl2->tl1A" (tl2 false) (tl1 false) 0,
    showE "tl2->taLA" (tl2 false) (taL false) 1, showE "tl2->enLA" (tl2 false) (enL false) 2,
    showE "taE->taEA" (taE false) (taE false) 0, showE "taE->enEA" (taE false) (enE false) 1,
    showE "taL->taLA" (taL false) (taL false) 0, showE "taL->enLA" (taL false) (enL false) 1,
    showE "enE->bkEA" (enE false) (bkE false) 0, showE "enL->bkLA" (enL false) (bkL false) 0,
    showE "bkE->sm" (bkE false) sm 1, showE "bkE->lp" (bkE false) lp 2, showE "bkL->rc" (bkL false) rc 1,
    showE "rc->sm" rc sm 0, showE "rc->lp" rc lp 1, showE "e->lp" entry lp 0, showE "e->sm" entry sm 1])
