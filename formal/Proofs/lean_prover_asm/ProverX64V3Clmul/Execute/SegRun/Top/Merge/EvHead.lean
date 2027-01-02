module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaStep

/-!
# The merge's events in `segments::run` (x86-64): the loop's head

The code walks the segment's `Vec<Event>` with R13 eight bytes past the current event and R14 at the `Vec`'s end:

- `EvReg c K a m`: the next event, the `K`-th from the end, at `a`, R14 at the end;
- `EvAt.events`: the `Vec` in output `j`: its words, its bytes below `2^64`, the next event and its window;
- `EvAt.toEvent`: from a leaf without writes to the event's read (`cEv`, `3070`);
- `evHead_step` (`3064`), `evStart_step` (`3022`): no event left, the counts' cut; or the next event's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes EventAt)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Trace (shl_apply ofNat_toNat')

@[expose] public section

/-- **The events' registers**: `K` events left, the next at `a`; R14 at the `Vec`'s end. -/
def EvReg [Host] (c : Ctx) (K : Nat) (a : BitVec 64) (m : MachineData) : Prop :=
  ∃ (o e : BitVec 64) (N : Nat), WordAt m.dmem (c.R + 176#64) 8 o.toNat ∧
    WordAt m.dmem (o + BitVec.ofNat 64 296) 8 e.toNat ∧ WordAt m.dmem (o + BitVec.ofNat 64 304) 8 N ∧ K ≤ N ∧
    a = e + BitVec.ofNat 64 (32 * (N - K)) ∧ reg m .r14 = e + BitVec.ofNat 64 (32 * N)

end

public section

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m : Mem GPow} {st st' : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

omit [Host] in
/-- Two places of a `Vec` below `2^64` bytes are one address only as one place. -/
theorem evPos_inj {e : BitVec 64} {N K : Nat} (hN : 32 * N < 2 ^ 64) (hK : K ≤ N) :
    e + BitVec.ofNat 64 (32 * (N - K)) = e + BitVec.ofNat 64 (32 * N) ↔ K = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat (add_left_cancel h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hN] at h1
    omega
  · rintro rfl
    rw [Nat.sub_zero]

/-- **The events in output `j`**: its `Vec`'s pointer `e` and length `N`; the next event, the `l.length`-th
from the end, and its window. -/
theorem EvAt.events [ObPin] (hL : Layout c) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st) :
    ∃ (o e : BitVec 64) (N : Nat), WordAt st.data.dmem (c.R + 176#64) 8 o.toNat ∧
      WordAt st.data.dmem (o + BitVec.ofNat 64 296) 8 e.toNat ∧ WordAt st.data.dmem (o + BitVec.ofNat 64 304) 8 N ∧
      l.length ≤ N ∧ 32 * N < 2 ^ 64 ∧
      ∀ v l', l = v :: l' → EventAt st.data.dmem (e + BitVec.ofNat 64 (32 * (N - l.length))) v ∧
        WinW c st.data.dmem o (e + BitVec.ofNat 64 (32 * (N - l.length))) 32 := by
  obtain ⟨s', gs, w, gj, ob, obl, hO, hl, -, -⟩ := h.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨-, hH, -⟩ := hO.out
  have hH' : SegWalk.Kit.HeapAt SegRun.walkConsts st.data.dmem (slot ob j) (slot ob j + 288#64)
    (slot ob j + 560#64) gj.1 (taken (midSeg w.1 gj (lastOf j gs.length))) gj.2.2 (obl j) := hH
  obtain ⟨hs, _, hc, _, x, sh, rs, lb, -, hseg, hP, hbl, -⟩ := hH'
  have hv : VecHdrAt st.data.dmem (slot ob j + 288#64) x.events gj.2.1.events.size := hseg.events
  have w1 := hv.2.1
  have w2 := hv.2.2.1
  rw [BitVec.add_assoc, show (288#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 296 from rfl] at w1
  rw [BitVec.add_assoc, show (288#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 304 from rfl] at w2
  obtain ⟨r, hr⟩ := id hl
  have hlen : r.length + l.length = gj.2.1.events.size := by
    rw [← Array.length_toList, ← hr, List.length_append]
  -- the `Vec`'s block, when it has an event
  have hblk : gj.2.1.events.size ≠ 0 → (x.events.ptr, 32 * x.events.cap.toNat) ∈ obl j := fun h0 ↦ by
    have hcap : x.events.cap ≠ 0 := fun e ↦ h0 (Nat.le_zero.mp (by simpa [e] using hv.2.2.2))
    have hb : (x.events.ptr, 32 * x.events.cap.toNat) ∈ x.events.block 32 := by
      rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hcap)]
      exact List.mem_singleton_self _
    rw [hbl]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold SegWalk.SegHdrs.blocks
    rw [hP.hx]
    simp only [List.append_assoc]
    exact List.mem_append_left _ hb
  have hwin : gj.2.1.events.size ≠ 0 → ∀ {o sz : Nat}, 0 < sz → o + sz ≤ 32 * x.events.cap.toNat →
      WinW c st.data.dmem (slot ob j) (x.events.ptr + BitVec.ofNat 64 o) sz := fun h0 _ _ hsz ho ↦
    h.env.winBlk hL hO.blocks.1 hj (.inr ⟨hO.blocks.2.sub j hj (hblk h0), hO.blocks.2.fresh j hj _ (hblk h0)⟩)
      hsz ho
  refine ⟨slot ob j, x.events.ptr, gj.2.1.events.size, hO.words.2.2.2.2, w1, w2, by omega, ?_, fun v l' hvl ↦ ?_⟩
  · -- below the frame's 2456 bytes' complement
    by_cases h0 : gj.2.1.events.size = 0
    · rw [h0]
      decide
    have hW := hwin h0 (o := 0) (sz := 32 * x.events.cap.toNat) (by have := hv.2.2.2; omega) (by omega)
    have hap := hW.ok.wrs (c.R - 8#64, 2456) (by simp [Top.wrs])
    have h1 := hW.ok.noWrap
    have h2 : NoWrap (c.R - 8#64) 2456 := h.env.objs.1.1 (c.R - 8#64, 2456) (by simp)
    have h3 := hv.2.2.2
    unfold Apart at hap
    unfold NoWrap at h1 h2
    dsimp only at hap
    omega
  · have hk : r.length < gj.2.1.events.size := by
      rw [hvl, List.length_cons] at hlen
      omega
    have e1 : gj.2.1.events.size - l.length = r.length := by omega
    have hg : gj.2.1.events.toList[r.length]? = some v := by
      rw [← hr, hvl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨_, hg'⟩ := List.getElem?_eq_some_iff.mp hg
    have he : EventAt st.data.dmem (x.events.ptr + BitVec.ofNat 64 (32 * r.length)) (gj.2.1.events[r.length]'hk) :=
      hseg.event r.length hk
    rw [e1]
    refine ⟨?_, hwin (by omega) (by decide) (by have := hv.2.2.2; omega)⟩
    rwa [← Array.getElem_toList, hg'] at he

/-- **To the next event's read** (`3070`) from a leaf without writes of a cut `A`: the event `v` at `a`, R13 eight bytes
past it, R14 at the end. -/
theorem EvAt.toEvent [ObPin] (hL : Layout c) {v : Event} {l' : List Event}
    (h : EvAt c i s t yp p n j es' bl own ab σ tb (v :: l') m st) (hg : BaseG c it g) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    {S : SState} (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + 3070)) {gs : List (Nat × Sym)} (hσ : ∀ q ∈ gs, 45 ≤ q.1)
    (hok : edgeOk2 gs A cEv 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered gs [] A cEv) = true) {a : BitVec 64}
    (h45 : gOf gs (A.envAt c.k g st.data) 45 = g 45) (h46 : gOf gs (A.envAt c.k g st.data) 46 = a)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat) (hr : EvReg c (l'.length + 1) a st'.data)
    (h13 : reg st'.data .r13 = a + 8#64) :
    ∃ g', BaseG c it g' ∧ EvAt c 3070 s t yp p n j es' bl own ab σ tb (v :: l') m st' ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEv (fun _ _ ↦ True) g' st' c.rel ∧ g' 45 = g 45 ∧ g' 46 = a ∧
      EventAt st'.data.dmem a v := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨o, e, N, hw, h296, h304, -, -, hev⟩ := h.events hL
  have ho : o = g 45 := BitVec.eq_of_toNat_eq (hw.2.symm.trans h176.2)
  subst ho
  -- the registers' `Vec` is output `j`'s
  obtain ⟨o', e', N', r1, r2, r3, -, ha, -⟩ := hr
  rw [hdm] at r1 r2 r3
  obtain rfl : o' = g 45 := BitVec.eq_of_toNat_eq (r1.2.symm.trans h176.2)
  obtain rfl : e' = e := BitVec.eq_of_toNat_eq (r2.2.symm.trans h296.2)
  obtain rfl : N' = N := r3.2.symm.trans h304.2
  obtain ⟨he, hW⟩ := hev v l' rfl
  rw [List.length_cons, ← ha] at he hW
  have hg' : BaseG c it (gOf gs (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hb14 : (cEv.envAt c.k (gOf gs (A.envAt c.k g st.data)) st'.data).base 14 = a :=
    (Env.base_eq (n := 32) (show (cEv.regions (gOf gs (A.envAt c.k g st.data)))[14]? = _ from rfl)).trans h46
  have hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEv (fun _ _ ↦ True)
      (gOf gs (A.envAt c.k g st.data)) st' c.rel := by
    refine win_next_of (B := cEv) hL hg hA hm (rest := [(46, 32)]) (al := [(.reg .r13, 14, 8)]) (bd := evAligned)
      rfl rfl rfl hpc hσ hok (fun x hx ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
        (fun _ h ↦ h) x (.inl hx)).elim .inl fun h ↦ False.elim h)
      (by rw [hdm, h45]; exact h176) (fresh_rw hg' (rest := [(46, 32)]) rfl (by decide) (fun q hq ↦ ?_)
        fun x x' q q' hne h1 h2 ↦ ?_) (fun q hq ↦ ?_)
      (evAligned_ok hL hg' (by
        show (cEv.regions _)[0]? = _
        rw [regions_of hg' (C := cEv) (rest := [outR, (46, 32)]) rfl]
        rfl)) trivial
    · obtain rfl := List.mem_singleton.mp hq
      show WinW c st'.data.dmem _ (gOf gs (A.envAt c.k g st.data) 46) 32
      rw [h45, h46, hdm]
      exact hW
    · -- one window
      have a1 := (List.getElem?_eq_some_iff.mp h1).1
      have a2 := (List.getElem?_eq_some_iff.mp h2).1
      simp only [List.length_cons, List.length_nil] at a1 a2
      omega
    · obtain rfl := List.mem_singleton.mp hq
      show reg st'.data .r13 = _ + BitVec.ofInt 64 8
      rw [hb14, h13]
      rfl
  exact ⟨_, hg', h.atPc hdm (base_of_at2 hA' rfl hL (hm.df.trans h.env.base.df)
    (by rw [hdm]; exact h.env.base.sofar)), hA', h45, h46, by rw [hdm]; exact he⟩

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m : Mem GPow} {st : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

/-- **The loop's head** (`3064`), the event before the next at R13 less eight bytes: no event left (`kC`), or the next
event's read (`kE`). -/
theorem evHead_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (h : EvAt c 3064 s t yp p n j es' bl own ab σ tb l m st) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH (evJ 3064) (fun _ _ ↦ True) g st c.rel)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    (hr : EvReg c l.length (reg st.data .r13 + 24#64) st.data) {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), l = [] → BaseG c it g' →
      EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g' st' c.rel →
      Eventually (step1 Host.exe) R st')
    (kE : ∀ (v : Event) (l' : List Event) (g' : Nat → BitVec 64) (st' : MachineState), l = v :: l' →
      BaseG c it g' → EvAt c 3070 s t yp p n j es' bl own ab σ tb (v :: l') m st' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEv (fun _ _ ↦ True) g' st' c.rel → g' 45 = g 45 →
      EvReg c (l'.length + 1) (g' 46) st'.data → reg st'.data .r13 = g' 46 + 8#64 →
      EventAt st'.data.dmem (g' 46) v → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨o, e, N, hw, h296, h304, -, hN, -⟩ := h.events hL
  obtain ⟨o', e', N', r1, r2, r3, hK', ha, h14⟩ := id hr
  obtain rfl : o' = o := BitVec.eq_of_toNat_eq (r1.2.symm.trans hw.2)
  obtain rfl : e' = e := BitVec.eq_of_toNat_eq (r2.2.symm.trans h296.2)
  obtain rfl : N' = N := r3.2.symm.trans h304.2
  -- the test: the next event at the end
  have hcond : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 24)) (.reg .r14)).eval
      ((evJ 3064).envAt c.k g st.data) = b → (l.length = 0 ↔ b = true) := fun hc ↦ by
    have h1 := cond_eqv hc
    rw [show (Sym.bin .add .W64 (.reg .r13) (.lit 24)).eval ((evJ 3064).envAt c.k g st.data) =
      reg st.data .r13 + 24#64 from Trace.add_apply _ _,
      show (Sym.reg .r14).eval ((evJ 3064).envAt c.k g st.data) = reg st.data .r14 from rfl, ha, h14,
      evPos_inj hN hK'] at h1
    exact h1
  refine At2.walkB hp hA wJ3064 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no event left
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero ((hcond hc.1).mpr rfl)
    obtain ⟨g', h1, h2, h3⟩ := h.toCounts hL hK hg hA (rest := []) rfl (by decide) (by decide) h176 hm
      wJ3064_regs.1 hpc wJ3064_0_3480.1 wJ3064_0_3480.2
    exact kC g' st' rfl h1 h2 h3
  · -- the next event
    have h0 : l.length ≠ 0 := fun h0 ↦ absurd ((hcond hc.1).mp h0) (by decide)
    obtain _ | ⟨v, l'⟩ := l
    · exact absurd rfl h0
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf wJ3064_regs.1
    have e13 : reg st'.data .r13 = 32#64 + reg st.data .r13 :=
      (hm.regs .r13 _ wJ3064_regs.2.1).trans (Trace.add_apply _ _)
    have e14 : reg st'.data .r14 = reg st.data .r14 := hm.regs .r14 _ wJ3064_regs.2.2
    have e46 : gOf wJ3064_σ0_3070 ((evJ 3064).envAt c.k g st.data) 46 = reg st.data .r13 + 24#64 := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .r13))
        (BitVec.ofNat 64 8) = _
      rw [Trace.add_apply]
      simp only [BinOp.apply, low_W64, ext_W64]
      show 32#64 + reg st.data .r13 - 8#64 = _
      generalize reg st.data .r13 = x
      bv_omega
    have hr' : EvReg c (l'.length + 1) (reg st.data .r13 + 24#64) st'.data :=
      ⟨o', e', N', by rw [hdm]; exact r1, by rw [hdm]; exact r2, by rw [hdm]; exact r3, hK', ha, e14.trans h14⟩
    have h13 : reg st'.data .r13 = reg st.data .r13 + 24#64 + 8#64 := by
      rw [e13]
      generalize reg st.data .r13 = x
      bv_omega
    obtain ⟨g', h1, h2, h3, h45, h46, h4⟩ := h.toEvent hL hg hA hm wJ3064_regs.1 hpc (gs := wJ3064_σ0_3070) (by decide)
      wJ3064_0_3070.1 wJ3064_0_3070.2 rfl e46 h176 hr' h13
    exact kE v l' g' st' rfl h1 h2 h3 h45 (by rw [h46]; exact hr') (by rw [h46]; exact h13)
      (by rw [h46]; exact h4)

/-- **The events' start** (`3022`), all of them left (`hall`): none (`kC`), or the first event's read (`kE`). -/
theorem evStart_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (h : EvAt c 3022 s t yp p n j es' bl own ab σ tb l m st) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEvents0 (fun _ _ ↦ True) g st c.rel)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    (hall : ∀ N, WordAt st.data.dmem (g 45 + BitVec.ofNat 64 304) 8 N → l.length = N) {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), l = [] → BaseG c it g' →
      EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g' st' c.rel →
      Eventually (step1 Host.exe) R st')
    (kE : ∀ (v : Event) (l' : List Event) (g' : Nat → BitVec 64) (st' : MachineState), l = v :: l' →
      BaseG c it g' → EvAt c 3070 s t yp p n j es' bl own ab σ tb (v :: l') m st' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEv (fun _ _ ↦ True) g' st' c.rel → g' 45 = g 45 →
      EvReg c (l'.length + 1) (g' 46) st'.data → reg st'.data .r13 = g' 46 + 8#64 →
      EventAt st'.data.dmem (g' 46) v → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨o, e, N, hw, h296, h304, -, hN, -⟩ := h.events hL
  obtain rfl : o = g 45 := BitVec.eq_of_toNat_eq (hw.2.symm.trans h176.2)
  have hlen := hall N h304
  have hb13 : (cEvents0.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cEvents0.regions g)[13]? = _ by rw [regions_of hg (rest := [outR]) rfl]; rfl)
  have v296 : (Sym.load 13 296 8).eval (cEvents0.envAt c.k g st.data) = e :=
    (SegWalk.Arith.Back.Get.load_of hb13 h296).trans (ofNat_toNat' e)
  have v304 : (Sym.load 13 304 8).eval (cEvents0.envAt c.k g st.data) = BitVec.ofNat 64 N :=
    SegWalk.Arith.Back.Get.load_of hb13 h304
  refine At2.walkB hp hA wEvents0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no event
    have h0 := (cond_test0 v304 (by omega) hc.1).mpr rfl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    obtain ⟨g', h1, h2, h3⟩ := h.toCounts hL hK hg hA (rest := []) rfl (by decide) (by decide) h176 hm
      wEvents0_regs.1 hpc wEvents0_0_3480.1 wEvents0_0_3480.2
    exact kC g' st' rfl h1 h2 h3
  · -- the first event
    have h0 : N ≠ 0 := fun h0 ↦ absurd ((cond_test0 v304 (by omega) hc.1).mp h0) (by decide)
    obtain _ | ⟨v, l'⟩ := l
    · exact absurd hlen.symm h0
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf wEvents0_regs.2.1
    have e46 : gOf wEvents0_σ1_3070 (cEvents0.envAt c.k g st.data) 46 = e := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8)
        ((Sym.load 13 296 8).eval (cEvents0.envAt c.k g st.data))) (BitVec.ofNat 64 8) = _
      rw [v296, Trace.add_apply]
      simp only [BinOp.apply, low_W64, ext_W64]
      show 8#64 + e - 8#64 = e
      bv_omega
    have h13 : reg st'.data .r13 = e + 8#64 := by
      refine (hm.regs .r13 _ wEvents0_regs.2.2.1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((Sym.load 13 296 8).eval _) = _
      rw [v296, Trace.add_apply]
      exact BitVec.add_comm _ _
    have h14 : reg st'.data .r14 = e + BitVec.ofNat 64 (32 * N) := by
      refine (hm.regs .r14 _ wEvents0_regs.2.2.2).trans ?_
      show BinOp.apply .add .W64 ((Sym.load 13 296 8).eval _) (BinOp.apply .shl .W64 ((Sym.load 13 304 8).eval _)
        (BitVec.ofNat 64 5)) = _
      rw [v296, v304, show BinOp.apply .shl .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * N) from
        shl_apply N 5 (by decide), Trace.add_apply]
    have hr' : EvReg c (l'.length + 1) e st'.data :=
      ⟨g 45, e, N, by rw [hdm]; exact h176, by rw [hdm]; exact h296, by rw [hdm]; exact h304, Nat.le_of_eq hlen,
        by rw [← hlen, List.length_cons, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero e).symm, h14⟩
    obtain ⟨g', h1, h2, h3, h45, h46, h4⟩ := h.toEvent hL hg hA hm wEvents0_regs.2.1 hpc (gs := wEvents0_σ1_3070)
      (by decide) wEvents0_1_3070.1 wEvents0_1_3070.2 rfl e46 h176 hr' h13
    exact kE v l' g' st' rfl h1 h2 h3 h45 (by rw [h46]; exact hr') (by rw [h46]; exact h13)
      (by rw [h46]; exact h4)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
