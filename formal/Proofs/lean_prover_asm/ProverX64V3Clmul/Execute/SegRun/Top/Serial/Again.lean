module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.AgainLeaves
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FreeStep
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2

/-!
# `continue 'loops` (x86-64): back to the loop's head

`again`: from `Leave.AgainAt` (1589 or 4753) with the pool's state, `frame1`'s buffer, if the function still has it, is freed, and the code is at the
loop's head (`Head`, 44) at the same model state. `free_head`: the buffer's `free` alone, from 1591.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre AgainAt)

@[expose] public section

/-- **What the way back carries**: the frame's ghosts, `segments::run`'s precondition and the pool's state at `s`, for the objects' blocks `bl` and
`frame1`'s buffer `buf`. -/
def BackP [Host] (c : Ctx) (it : BitVec 64) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (bl buf : List Region) (σ : RtState)
    (tb : Option GPowHdr) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  BaseG c it g ∧ m.df = false ∧ Sofar c σ (bl ++ buf) tb m.dmem ∧
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es') bl tb (c.virt m.dmem) ∧ PoolAt c σ tb (bl ++ buf) m.dmem

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {σ : RtState} {bl buf : List Region} {tb : Option GPowHdr} {st : MachineState} {s : WalkState GPow}
  {es' : List ProverAsm.Model.Trace.Emit} {g : Nat → BitVec 64}

/-- The base regions of a template without windows. -/
theorem sc_regions (hg : BaseG c it g) {A : Cut2} {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hA : A = sc i regs words (ret := ret)) : A.regions g = baseRegions c := by
  subst hA
  exact (hg.regions i regs words [] [] [] [] [] ret [] [] []).trans (List.append_nil _)

/-- **An edge of the way back**: `BackP` at the next template. -/
theorem back_next (hpre : EntryPre c) (hL : Layout c) {A B : Cut2} {i ret i' ret' : Nat} {regs regs' : List (Reg64 × Sym)}
    (hAe : A = sc i regs (ret := ret)) (hBe : B = sc i' regs' (ret := ret'))
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A (BackP c it s es' bl buf σ tb) g st c.rel) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    (hlim : Prep.FrLim lim) (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true)
    (hok : writesWithin S lim = true ∧ edgeOk2 σs A B 13 S lim = true ∧ (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hpc : st'.pc = Host.addrOf (c.k + i')) :
    At2 c.k c.m0 frameSize (Out c) NoH B (BackP c it s es' bl buf σ tb) (gOf σs (A.envAt c.k g st.data)) st' c.rel := by
  obtain ⟨hg, hdf, hso, hP, hsite⟩ := hA.p
  have hl := Prep.leaf_of hA (by rw [sc_regions hg hAe]; rfl) hso hm hok.1 hlim
  exact (sc_next hL hg hBe hA hm hσ hok.2.1 hok.2.2 hpc ⟨hg.of_gOf hσ fun _ ↦ rfl, hm.df.trans hdf, hl.sofar,
    hP.leaf hpre hL (fun _ ↦ Iff.rfl) hso hl, hsite.leaf hL hso hl h64⟩).1

/-- **At the loop's head** without a buffer. -/
theorem back_head (hL : Layout c) (hcont : Cont c s) (hE : ContE c s es')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH head (BackP c it s es' bl [] σ tb) g st c.rel) : Head c s es' bl σ tb st := by
  obtain ⟨hg, hdf, hso, hP, hsite⟩ := hA.p
  rw [List.append_nil] at hso hsite
  exact
    { base := base_of_at2 hA (C := head) rfl hL hdf hso
      pre := hP
      slots := ⟨it, sc_headSlots hA (C := head) rfl hg⟩
      site := hsite
      cont := hcont
      contE := hE }

/-- **The buffer's `free`**, from 1591 to the loop's head. -/
theorem back_free (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcont : Cont c s)
    (hE : ContE c s es') {b : Region} (hb : b ∉ bl)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH frR (fun g m ↦ BackP c it s es' bl [b] σ tb g m ∧ g 180 = b.1) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', Head c s es' bl σ' tb st') st := by
  obtain ⟨⟨hg, hdf, hso, hP, hsite⟩, h180⟩ := hA.p
  obtain ⟨hw, hrsp, hrdi, hok, hcv⟩ := fr_leaf
  refine At2.walkB (A := frR) hp hA wFr ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  refine (sc_free hpre hL hfree (A := frR) (B := fr1) (i' := 1600) (regs' := []) (words' := []) (ret' := 0) (own' := []) rfl hg hA
    (sc_regions hg (A := frR) (i := 1591) (regs := [(.r12, .var 180)]) (words := []) (ret := 1600) rfl) hP hso hdf hm1 hrsp hw limFr_fr (by decide) hsite hpc1 (List.mem_singleton_self b) hb
    ((hm1.regs .rdi _ hrdi).trans h180) (fun y ↦ by simp) (σs := []) (fun _ h ↦ absurd h List.not_mem_nil) hok hcv).bind fun st2 hB ↦ ?_
  rw [Merge.gC_nil] at hB
  obtain ⟨hg2, hdf2, d1, σ', -, -, hso2, hP2, hsite2⟩ := hB.p
  have hs2 := sc_headSlots hB (C := fr1) rfl hg2
  have hC : At2 c.k c.m0 frameSize (Out c) NoH fr1 (BackP c it s es' bl [] σ' tb) _ st2 c.rel :=
    ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born,
      hg2, hdf2, hso2, hP2, hsite2 (hsite.it_eq (sc_headSlots hA (C := frR) rfl hg) ▸ hs2.inTask)⟩
  refine At2.walkB hp hC wFr1 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨σ', back_head hL hcont hE (back_next hpre hL (A := fr1) (B := head) (i := 1600) (regs := []) (ret := 0) rfl rfl hC hm3 (σs := [])
    (fun _ h ↦ absurd h List.not_mem_nil) limFr1_fr (by decide) fr1_head hpc3)⟩

/-- **The free of a block of the function's own before the loop's head** (1591, `.LBB485_202`), its pointer in R12: on to the head at `s`. -/
theorem free_head (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) {b : Region}
    (hb : Base c 1591 σ (bl ++ [b]) tb st) (hr : reg st.data .r12 = b.1)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es') bl tb (c.virt st.data.dmem))
    (hs : ∃ it, HeadSlots c it st.data.dmem) (hbl : b ∉ bl) (hsite : PoolAt c σ tb (bl ++ [b]) st.data.dmem) (hcont : Cont c s)
    (hE : ContE c s es') : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', Head c s es' bl σ' tb st') st := by
  obtain ⟨it, hs⟩ := hs
  have hg : BaseG c it (baseGhosts c it fun _ ↦ reg st.data .r12) := baseG_baseGhosts c it _
  have no : ∀ {α : Type} {P : α → Prop}, ∀ q ∈ ([] : List α), P q := fun _ h ↦ absurd h List.not_mem_nil
  have hA := at2_of_base (P := fun g m ↦ BackP c it s es' bl [b] σ tb g m ∧ g 180 = b.1) hb hL hg hs (C := frR) (regs := [(.r12, .var 180)])
    (words := []) (rs := []) (al := []) (ro := []) (born := []) (vregs := []) (ret := 1600) (labs := []) (bnds := []) (dty := []) rfl no
    (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; rfl) no no no no no
    (fun r b n hr' h' ↦ by
      rw [sc_regions hg (A := frR) (i := 1591) (regs := [(.r12, .var 180)]) (words := []) (ret := 1600) rfl, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr')] at h'
      cases h') ⟨⟨hg, hb.df, hb.sofar, h, hsite⟩, hr⟩
  exact back_free hp hpre hL hfree hcont hE hbl hA

/-- The flag's test, as the walks have it. -/
theorem flag_test {E : Env} (h0 : E.base 0 = c.R - 8#64) {f : Nat} (h : WordAt E.mem0 (c.R + 7#64) 1 f) :
    Leave.cFlag.eval E = !decide (f = 0) := by
  have hf : f < 256 := by
    have := LoopEnv.lt_of_wordAt h
    simpa using this
  have e : (Sym.load 0 15 1).eval E = BitVec.ofNat 64 f :=
    ProverX64V3Clmul.Trace.eval_load (by rw [h0, Merge.frame_add c 7]; exact h)
  show (!(low .W8 ((Sym.load 0 15 1).eval E) == low .W8 (BitVec.ofNat 64 0))) = _
  rw [e]
  congr 1
  rw [beq_eq_decide]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega

/-- **`continue 'loops`**, from 1589 or 4753 to the loop's head, at the same state: `frame1`'s buffer is freed. The pool's state stays. -/
theorem again (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) {i : Nat}
    (h : AgainAt c i s es' bl buf σ tb st) (hsite : PoolAt c σ tb (bl ++ buf) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', Head c s es' bl σ' tb st') st := by
  obtain ⟨it, hs⟩ := h.slots
  have hg : BaseG c it (baseGhosts c it fun _ ↦ reg st.data .r12) := baseG_baseGhosts c it _
  set g := baseGhosts c it fun _ ↦ reg st.data .r12
  have hP : BackP c it s es' bl buf σ tb g st.data := ⟨hg, h.base.df, h.base.sofar, h.pre, hsite⟩
  obtain ⟨f, hf, hbuf⟩ := h.flag
  have hoff : ∀ b, buf = [b] → b ∉ bl := fun b e hb ↦ by
    have hl := h.base.sofar.live_of_lv (List.mem_append_left _ hb)
    refine not_apart_self (h.base.sofar.apart.2.2 b hl).2.2.2.2.1 ((List.pairwise_append.mp h.disj.2).2.2 b hb b ?_)
    rw [e]
    exact List.mem_singleton_self _
  have no : ∀ {α : Type} {P : α → Prop}, ∀ q ∈ ([] : List α), P q := fun _ h ↦ absurd h List.not_mem_nil
  rcases h.site with rfl | rfl
  · -- 1589: the buffer's pointer in R12
    have hA : At2 c.k c.m0 frameSize (Out c) NoH ag1589 (BackP c it s es' bl buf σ tb) g st c.rel :=
      at2_of_base h.base hL hg hs (C := ag1589) (regs := [(.r12, .var 180)]) (words := []) (rs := []) (al := []) (ro := []) (born := [])
        (vregs := []) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl no
        (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; rfl) no no no no no
        (fun r b n hr h' ↦ by
          rw [sc_regions hg (A := ag1589) rfl, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h'
          cases h') hP
    have hfl := flag_test (E := ag1589.envAt c.k g st.data) (sc_at hA (C := ag1589) rfl).2 hf
    refine At2.walkB hp hA wAg1589 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · obtain rfl : buf = [] := (hbuf.resolve_right fun h' ↦ by
        have := hfl.symm.trans hc.1
        rw [decide_eq_true h'.1] at this
        cases this).2
      exact .done _ ⟨σ, back_head hL h.cont h.contE (back_next hpre hL (A := ag1589) (B := head) (i := 1589) (regs := [(.r12, .var 180)])
        (ret := 0) rfl rfl hA hm1 (σs := []) no no (by decide) ag1589_head hpc1)⟩
    · obtain ⟨-, b, rfl, -⟩ := hbuf.resolve_left fun h' ↦ by
        have := hfl.symm.trans hc.1
        rw [decide_eq_false h'.1] at this
        cases this
      have hB := back_next hpre hL (A := ag1589) (B := frR) (i := 1589) (regs := [(.r12, .var 180)]) (ret := 0) rfl rfl hA hm1 (σs := []) no
        no (by decide) ag1589_free hpc1
      exact back_free hp hpre hL hfree h.cont h.contE (hoff b rfl)
        ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hB.p, h.ptr rfl b (List.mem_singleton_self b)⟩
  · -- 4753: at `R + 48`
    have hA : At2 c.k c.m0 frameSize (Out c) NoH ag4753 (BackP c it s es' bl buf σ tb) g st c.rel :=
      at2_of_base h.base hL hg hs (C := ag4753) (regs := []) (words := []) (rs := []) (al := []) (ro := []) (born := [])
        (vregs := []) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl no no no no no no no
        (fun r b n hr h' ↦ by
          rw [sc_regions hg (A := ag4753) rfl, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h'
          cases h') hP
    have h0 := (sc_at hA (C := ag4753) rfl).2
    have hfl := flag_test (E := ag4753.envAt c.k g st.data) h0 hf
    refine At2.walkB hp hA wAg4753 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · obtain rfl : buf = [] := (hbuf.resolve_right fun h' ↦ by
        have := hfl.symm.trans hc.1
        rw [decide_eq_true h'.1] at this
        cases this).2
      exact .done _ ⟨σ, back_head hL h.cont h.contE (back_next hpre hL (A := ag4753) (B := head) (i := 4753) (regs := [])
        (ret := 0) rfl rfl hA hm1 (σs := []) no no (by decide) ag4753_head hpc1)⟩
    · obtain ⟨-, b, rfl, h48⟩ := hbuf.resolve_left fun h' ↦ by
        have := hfl.symm.trans hc.1
        rw [decide_eq_false h'.1] at this
        cases this
      have hB := back_next hpre hL (A := ag4753) (B := frR) (i := 4753) (regs := []) (ret := 0) rfl rfl hA hm1
        (σs := [(180, .load 0 56 8)]) (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; decide) no (by decide) ag4753_free hpc1
      have e : (Sym.load 0 56 8).eval (ag4753.envAt c.k g st.data) = b.1 := by
        have h' := ProverX64V3Clmul.Trace.eval_load (env := ag4753.envAt c.k g st.data) (r := 0) (off := 56) (n := 8) (v := b.1.toNat)
          (by rw [h0, Merge.frame_add c 48]; exact h48)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h'
        exact h'
      exact back_free hp hpre hL hfree h.cont h.contE (hoff b rfl)
        ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hB.p, e⟩

end

#guard_axioms again
#guard_axioms free_head

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
