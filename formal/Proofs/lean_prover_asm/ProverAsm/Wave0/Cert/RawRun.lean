import ProverAsm.Wave0.Cert.TabsRel

/-!
# The lengths of the folded tables' sections (depends on the pinned lists)

`run_k`: 25 tables each, on their addresses and lengths alone.
-/

namespace Wave0.Cert

noncomputable section

open Lean Meta Elab Command NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge Wave0.Host

noncomputable def zip3 : List FnX := (pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes

#kernel_true raw_code : pairsEq (zip3.map fun x => (x.1.2, x.2.foldl (· + ·) 0)) codeLit

def tail2 (t : Nat × Nat × Nat) : Nat × Nat := (t.2.1, t.2.2)
noncomputable def roKs : List (Nat × Nat) := roLit.map tail2

/-- The run lengths of the tables `a` to `a + 24`. -/
noncomputable def runOk (a : Nat) : Bool := pairsEq (foldF roKs a ((roKs.drop a).take 25)) ((runLit.drop a).take 25)

theorem run_step {a b : Nat} (h : foldF roKs 0 (roKs.take a) = runLit.take a) (hl : Nat.ble a roKs.length = true)
    (hc : runOk a = true) (hb : a + 25 = b) : foldF roKs 0 (roKs.take b) = runLit.take b := by
  subst hb
  rw [List.take_add, List.take_add, foldF_append, h, List.length_take, Nat.min_eq_left (Nat.ble_eq.mp hl), Nat.zero_add,
    pairsEq_eq hc]

elab "#run_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let t ← `(runOk $(quote (25 * k)))
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"run_{k}") (← elabBool t)

-- the kernel's step budget is one command's: two parts each
#run_chunks 0 2
#run_chunks 2 4
#run_chunks 4 6
#run_chunks 6 8
#run_chunks 8 10
#run_chunks 10 12
#run_chunks 12 14
#run_chunks 14 16
#run_chunks 16 18
#run_chunks 18 20
#run_chunks 20 22
#run_chunks 22 24
#run_chunks 24 26
#run_chunks 26 28
#run_chunks 28 30
#run_chunks 30 31
#kernel_true run_len : Nat.beq roKs.length 751 && Nat.beq runLit.length 751


end

end Wave0.Cert
