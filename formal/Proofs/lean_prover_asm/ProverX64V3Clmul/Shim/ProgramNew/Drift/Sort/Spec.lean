module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeUp
public import ProverAsm.Heavy

/-!
# `drift::sort`'s contract from its code

The loop, by its cuts: a run's creation from `hd` (`run_made`) reaches its depth `dp`, then the push `ps`
or the merge loop's head `mh`. From `mh` each merge (`merge_run`) returns to `mh` with the stack one
shorter, or to `ps` (`mh_loop`, by induction on the stack's length). Each push past the scan's end goes
back to `hd`, `mh` or `ps` with the scan (ghost 23) further on (`ps_loop`, by induction on the entries
past the scan), until the return (`DoneD`).

`drift_spec`: `DriftSpec`, given `quicksort`'s contract on at most `32` entries (the eager runs), in the
lazy mode `quicksort`'s for a limit `L ≥ 28` (the merges and the final call), and `memcpy`'s.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverAsm.Commit.X64 (sub_toNat)
open Kit (Hv)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **A run made**: from its creation to its depth, the scan kept. -/
theorem run_made (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq Lq : Nat} (hSq : Sq + F ≤ S) (hqs32 : QsSpecLe rt Sq Lq 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧ g' 23 = g 23) st := by
  have short : ∀ {g1 : Nat → BitVec 64} {s : MachineState}, g1 23 = g 23 →
      At2 k m0 F (Out σ S m0) (Hv m0) sh (Pq rt σ S m0 sh (PSh m0 xs eager)) g1 s →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 xs eager)) g' st' ∧
          g' 23 = g 23) s := by
    intro g1 s e1 h
    refine Eventually.bind (sh_step hp hS hpre hqs32 hSq h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩
    · exact .done _ ⟨g2, h, e2.trans e1⟩
    · exact (q1r_step hp hS hpre h).mono fun _ ⟨g3, h, e3⟩ => ⟨g3, h, e3.trans (e2.trans e1)⟩
  refine Eventually.bind (hd_step hp hS hpre hA) fun s h => ?_
  rcases h with ⟨g1, h, e1⟩ | h | ⟨g1, h, e1⟩
  · exact short e1 h
  · exact .done _ h
  · refine Eventually.bind (run_go hp hS hpre h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩
    · exact .done _ ⟨g2, h, e2.trans e1⟩
    · exact short (e2.trans e1) h

/-- **A merge**, from `mh2`: its runs' `quicksort`s, then the physical merge; to `mh` or `ps`. -/
theorem merge_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hSq : Sq + F ≤ S) (hqs : eager = false → QsSpec rt Sq L) (hL : 28 ≤ L)
    (hcpy : MemcpySpec rt (S - F)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mh2 (Pq rt σ S m0 mh2 (PMh2 m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (MergeOut rt S σ eager xs m0 k g) st := by
  have hcp : ∀ {s : MachineState} {g' : Nat → BitVec 64}, KeepM g g' →
      At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' s →
      Eventually (step1 Host.exe) (MergeOut rt S σ eager xs m0 k g) s := fun e h =>
    (cp_run hp hS hpre hcpy h).mono fun _ => MergeOut.keep e
  have hqr : ∀ {s : MachineState} {g' : Nat → BitVec 64}, KeepM g g' →
      At2 k m0 F (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 xs eager)) g' s →
      Eventually (step1 Host.exe) (MergeOut rt S σ eager xs m0 k g) s := fun e1 h => by
    refine Eventually.bind (qr_step hp hS hpre h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | h
    · exact hcp (KeepM.trans e1 e2) h
    · exact .done _ (MergeOut.keep e1 h)
  refine Eventually.bind (mh2_step hp hS hpre hqs hSq hL hA) fun s h => ?_
  rcases h with ⟨g1, h, e1⟩ | ⟨g1, h, e1⟩ | h
  · refine Eventually.bind (ql_step hp hS hpre hqs hSq hL h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩ | h
    · exact hcp (KeepM.trans e1 e2) h
    · exact hqr (KeepM.trans e1 e2) h
    · exact .done _ (MergeOut.keep e1 h)
  · refine Eventually.bind (ts_step hp hS hpre hqs hSq hL h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩ | h
    · exact hcp (KeepM.trans e1 e2) h
    · exact hqr (KeepM.trans e1 e2) h
    · exact .done _ (MergeOut.keep e1 h)
  · exact .done _ h

/-- **The merge loop runs to the push**: by induction on the stack's length, each merge one shorter; the
scan kept. -/
theorem mh_loop (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hSq : Sq + F ≤ S) (hqs : eager = false → QsSpec rt Sq L) (hL : 28 ≤ L)
    (hcpy : MemcpySpec rt (S - F)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 26).toNat = n →
      At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
          g' 23 = g 23) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    obtain ⟨-, -, -, -, -, -, -, W, N, R, rs, ds, hl, -, -, -, h26, -, h2⟩ := hA.p
    have h1 : 1 ≤ (g 26).toNat := by
      have := hl.2.2.2.2.1.1
      omega
    have hdec : (BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1)).toNat = (g 26).toNat - 1 :=
      sub_toNat (x := g 26) (y := BitVec.ofNat 64 1) h1
    refine Eventually.bind (mh_step hp hS hpre hA) fun s h => ?_
    rcases h with h | ⟨g1, h, e1, e50⟩
    · exact .done _ h
    refine Eventually.bind (merge_run hp hS hpre hSq hqs hL hcpy h) fun s h => ?_
    rcases h with ⟨g2, h, e23, e26⟩ | ⟨g2, h, e2⟩
    · exact (ih _ (by rw [e26, e50, hdec]; omega) rfl h).mono
        fun _ ⟨g3, h, e3⟩ => ⟨g3, h, e3.trans (e23.trans e1)⟩
    · exact .done _ ⟨g2, h, e2.trans e1⟩

/-- **From the push to the return**: by induction on the entries past the scan, each push past its end
moving it on. -/
theorem ps_loop (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq Lq L : Nat} (hSq : Sq + F ≤ S) (hqs32 : QsSpecLe rt Sq Lq 32)
    (hqs : eager = false → QsSpec rt Sq L) (hqsS : eager = false → QsSpec rt S L) (hL : 28 ≤ L)
    (hcpy : MemcpySpec rt (S - F)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, xs.length - (g 23).toNat = n →
      At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g st →
      Eventually (step1 Host.exe) (DoneD rt S σ xs m0) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    -- a push with the scan past `g`'s
    have hps : ∀ {g' : Nat → BitVec 64} {s : MachineState}, (g 23).toNat < (g' 23).toNat →
        (g' 23).toNat ≤ xs.length →
        At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' s →
        Eventually (step1 Host.exe) (DoneD rt S σ xs m0) s := fun h1 h2 h => ih _ (by omega) rfl h
    -- the merge loop, then such a push
    have hmh : ∀ {g' : Nat → BitVec 64} {s : MachineState}, (g 23).toNat < (g' 23).toNat →
        (g' 23).toNat ≤ xs.length →
        At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' s →
        Eventually (step1 Host.exe) (DoneD rt S σ xs m0) s := fun h1 h2 h =>
      Eventually.bind (mh_loop hp hS hpre hSq hqs hL hcpy _ rfl h) fun _ ⟨g'', h, e⟩ =>
        hps (by rw [e]; exact h1) (by rw [e]; exact h2) h
    refine Eventually.bind (ps_step hp hS hpre hqsS hL hA) fun s h => ?_
    rcases h with ⟨g1, h, h1, h2⟩ | ⟨g1, h, h1, h2⟩ | ⟨g1, h, h1, h2⟩ | h
    · refine Eventually.bind (run_made hp hS hpre hSq hqs32 h) fun s ⟨g2, h, e2⟩ => ?_
      refine Eventually.bind (dp_step hp hS hpre h) fun s h => ?_
      rcases h with ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩
      · exact hps (by rw [e3, e2]; exact h1) (by rw [e3, e2]; exact h2) h
      · exact hmh (by rw [e3, e2]; exact h1) (by rw [e3, e2]; exact h2) h
    · exact hmh h1 h2 h
    · exact hps h1 h2 h
    · exact .done _ h

/-- **`drift::sort`'s contract**, given `quicksort`'s on at most `32` entries, in the lazy mode
`quicksort`'s for a limit `L ≥ 28`, and `memcpy`'s. The callees run below the frame, with `Sq` bytes of
stack; the final `quicksort` is a tail call, so its contract is also taken with `S` (`hqsS`). -/
theorem drift_spec (hp : Placed code k) {Sq Lq L : Nat} (hSq : Sq + F ≤ S) (hqs32 : QsSpecLe rt Sq Lq 32)
    (hqs : eager = false → QsSpec rt Sq L) (hqsS : eager = false → QsSpec rt S L) (hL : 28 ≤ L)
    (hcpy : MemcpySpec rt (S - F)) : DriftSpec rt S eager := by
  intro σ xs m0 hpre
  have hS : F ≤ S := by omega
  have hl : Kraken.label! driftLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hps := ps_loop hp hS hpre hSq hqs32 hqs hqsS hL hcpy
  refine Eventually.bind (entry_step hp hS hpre) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (run_made hp hS hpre hSq hqs32 hA) fun _ ⟨_, h, _⟩ => ?_
  refine Eventually.bind (dp_step hp hS hpre h) fun _ h => ?_
  rcases h with ⟨_, h, -⟩ | ⟨_, h, -⟩
  · exact hps _ rfl h
  · exact Eventually.bind (mh_loop hp hS hpre hSq hqs hL hcpy _ rfl h) fun _ ⟨_, h, _⟩ => hps _ rfl h

end

end

#guard_axioms drift_spec

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
