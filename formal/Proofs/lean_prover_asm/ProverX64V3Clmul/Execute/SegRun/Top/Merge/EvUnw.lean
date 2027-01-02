module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvRead

/-!
# The merge's events in `segments::run` (x86-64): the failure, and `Unwritten`

- `EvM.toFail`: a leaf to the failure's exit (`4339`, `FailA`) from an event whose replay fails;
- `evU_step`: `Unwritten a` from its read (`3070`), through the cell's page (`3187`) and its state's test (`3189`), to
  the next event's head or the failure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (EventAt stateCode)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The failure's exit** (`4339`): the merge of output `j` failed. -/
def EvFail [ObPin] [Host] (F : EvFix) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  BaseG F.c F.it g ∧ (∃ (bl : List Region) (σ : RtState) (tb : Option GPowHdr),
    FailA F.c F.s F.t F.yp F.p F.n F.j F.es' bl F.own F.ab σ tb st) ∧
    At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH cFailA (fun _ _ ↦ True) g st F.c.rel

end

public section

variable [Host] {F : EvFix} {A : Cut2} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {rest : List (Nat × Nat)} {v : Event}

/-- **A leaf of scratch writes to the failure's exit**, the event `v`'s replay failing; the objects at whatever memory
`mo` holds. -/
theorem EvM.toFail [ObPin] (hL : Layout F.c) (h : EvM F A [] (v :: l) m mo g st)
    (hno : EvAll F fun sk ↦ replay sk m v = none) (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hm : Match (A.envAt F.c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true)
    (hpc : st'.pc = Host.addrOf (F.c.k + 4339)) (hok : edgeOk2 [] A cFailA 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [] [] A cFailA) = true) : EvFail F g st' := by
  obtain ⟨⟨bl, σ, tb, hE⟩, -, -, h176⟩ := h.leaf hL hrs hm hw
  have hA' : At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH cFailA (fun _ _ ↦ True)
      (gOf [] (A.envAt F.c.k g st.data)) st' F.c.rel :=
    win_next_of (B := cFailA) hL h.base h.at2 hm (rest := []) (al := []) (bd := []) rfl rfl rfl hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hok
      (fun x hx ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h)
      h176 (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) trivial
  have hE' := hE.atPc (st' := st') rfl
    (base_of_at2 (i := 4339) hA' rfl hL (hm.df.trans hE.env.base.df) hE.env.base.sofar)
  have henv := hE'.env
  rw [List.append_nil] at henv
  obtain ⟨s', gs, w, gj, ob, obl, hO, -, hmg, hobj⟩ := hE'.model
  exact ⟨h.base, ⟨bl, σ, tb, failA_of_event henv hE'.passE hE'.kitOff hE'.aEnd hO hmg (hno s' gs w gj hO.segs hO.gj')
    hobj⟩, hA'⟩

/-- **`Unwritten a`** from its read: the next event's head with the same memory (`kL`), or the failure (`kF`). -/
theorem evU_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) {a : Nat} (h : EvS F cEv (.unwritten a :: l) m g st)
    (hv : EventAt st.data.dmem (g 46) (.unwritten a)) (hr : EvReg F.c (l.length + 1) (g 46) st.data)
    (h13 : reg st.data .r13 = g 46 + 8#64) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m g' st' → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine readU_step hp hL h hv hr h13 kL fun g1 st1 h1 hlt hs hg hax hcur ↦ ?_
  obtain ⟨rax, rcx, -, -, -, r13, r14, hmem, hwr⟩ := wPg3187_f0
  refine h1.page hp hL hlt hg hax wPg3187 hwr hmem rcx rax rfl wPg3187_0_3189.1 wPg3187_0_3189.2
    fun g2 st2 h2 _ hc hd hm2 ↦ ?_
  have hcur2 : EvCur F l.length st2.data := by
    unfold EvCur
    rw [show reg st2.data .r13 = reg st1.data .r13 from hm2.regs .r13 _ r13]
    exact h1.leaf_reg hL (rest := [(46, 8)]) rfl hm2 hwr r14 hcur
  have hrs2 : (evCl 3189 .rcx .rax).rs = Serial.baseRs ++ outR :: [(46, 32)] := rfl
  obtain ⟨-, hV⟩ := h2.cellVals hL hlt hc
  -- the state's test
  have tst : ∀ {b : Bool}, (SBool.not (.cmp .eq .W8 (.load 14 28 1) (.lit 2))).eval
      ((evCl 3189 .rcx .rax).envAt F.c.k g2 st2.data) = b →
      ((m.cells a).state = .written ↔ b = false) := fun {b} hb ↦ by
    have h' := cond_state (E := (evCl 3189 .rcx .rax).envAt F.c.k g2 st2.data) (a := .load 14 28 1) (k := .lit 2)
      (s := (m.cells a).state) (s' := .written) (b := !b) hV.s rfl (by
        rw [← hb]
        exact (Bool.not_not _).symm)
    rw [h', Bool.not_eq_true']
  obtain ⟨-, -, -, q13, q14, -, hw2⟩ := wCl3189_f0
  refine At2.walkB hp h2.at2 wCl3189 ⟨trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · -- unwritten or linked: the next event
    have hst : (m.cells a).state ≠ .written := fun e ↦ absurd ((tst hc3.1).mp e) (by decide)
    have h3 := h2.toJoin hL hrs2 hm3 hw2 hpc3 wCl3189_0_3064.1 wCl3189_0_3064.2
    refine kL _ _ (h3.step fun s' gs w gj a1 a2 ↦ ?_) ?_
    · show replay _ m _ = _
      rw [replay_unwritten]
      exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨_, _, b3⟩ ↦ hst b3)
    · unfold EvCur
      rw [show reg st3.data .r13 = reg st2.data .r13 from hm3.regs .r13 _ q13]
      exact h2.leaf_reg hL hrs2 hm3 hw2 q14 hcur2
  · -- written: the failure
    refine kF _ _ (h2.toFail hL (fun s' gs w gj a1 a2 ↦ ?_) hrs2 hm3 hw2 hpc3 wCl3189_0_4339.1 wCl3189_0_4339.2)
    show replay _ m _ = _
    rw [replay_unwritten]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hs s' gs w gj a1 a2, hlt, (tst hc3.1).mpr rfl⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
