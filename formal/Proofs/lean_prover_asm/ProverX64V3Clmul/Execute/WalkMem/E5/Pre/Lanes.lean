module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Input
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.LanesHeld
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Run
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the lanes' push

From `keccak_input`'s `Ok` (`InputDone`): with the `Vec<Lanes>` full (4214), the handler calls
`RawVec<Lanes>::grow_one(la)` (`wLg`, 200-byte elements aligned to `8`); then (4217) it pushes the
lanes (`wLp`) and reaches the inlined `keccak_f` (4237): `PushDone`, from which the rounds start
(`RoundsPre`).

- `lanesCap_of_held`: the `Vec<Lanes>`'s buffer, `200 · cap` bytes, is below `2^63`: when the
  capacity is not `0` it is a live block, which the runtime keeps below `2^61` bytes
  (`LiveMapped`).
- `On.lanesGrowPre`: `grow_one`'s precondition (`GrowOnePreFor 200`) at its call from the loop.
- `push_at`: the push from its state (`LanesAt`) to 4237, the loop with the lanes pushed
  (`On.of_lanesAt`).
- `push_ok`: from `InputDone` to `PushDone` at 4237, through `grow_one` (its contract
  `GrowOneAbortFor lanesGrowOneSym 200 8`) or not; `PushDone.roundsPre`, the rounds' precondition;
  `PushDone.afterRounds`, the loop's state at 4718 from the rounds' postcondition (`RoundsDone`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open ProverX64V3Clmul.Runtime (FailStop GrowOneAbortFor GrowFits)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Statement.RawVec (GrowOnePreFor)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The `Vec<Lanes>`'s buffer is below `2^63` bytes**: when its capacity is not `0`, its block
`(ptr, 200 · cap)` is one of the loop's blocks, live (`Held.live`), which the runtime keeps below
`2^61` bytes (`LiveMapped`). -/
theorem lanesCap_of_held {d d' : DataMem} (H : Held c s d) (hlm : LiveMapped s.σ d') :
    lanesBytes * s.hk.cap.toNat < 2 ^ 63 := by
  by_cases h0 : s.hk.cap = 0
  · simp [h0]
  · have hb : (s.hk.ptr, lanesBytes * s.hk.cap.toNat) ∈ s.blocks :=
      LS.mem_blocks.2.2.2.2 (by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton])
    exact Nat.lt_trans (hlm _ (H.live _ hb).1).2.2.2.1 (by decide)

/-- **`grow_one<Lanes>`'s precondition from the loop**: from the loop's state `s` at `m0`, the
handler spills frame bytes (`W0`, off what `Held` reads) and calls `grow_one` (RSP `R - 8`) on the
`Vec<Lanes>` (RDI `la`): its header `hk`, its buffer below `2^63` bytes and live, the header, the
callee's stack and the buffer apart, the header none of the runtime's nor a GOT slot. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lanesGrowPre {m0 m : MachineData}
    (h : On c s L m0) (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false)
    (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p)
    (hrdi : reg m .rdi = c.la) :
    GrowOnePreFor lanesBytes c.rt c.S s.σ s.hk m := by
  have P := h.memCallPre hrsp hdf hk0 hs0 hW0
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2 hp
  obtain ⟨hS, hR⟩ := h.stackN
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  have hRS : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have hlaR : (c.la, 24) ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hlaT : (c.la, 24) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
  have hnwL := H1.disj.1 _ hlaR
  have hblk : ∀ b ∈ s.hk.block lanesBytes, b ∈ s.blocks := fun b hb ↦ LS.mem_blocks.2.2.2.2 hb
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp H1.disj.2
  -- The header's 16 bytes apart from the callee's stack and from the buffer.
  have apS : Apart c.la 16 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    have := H1.stack.1 _ (List.mem_append_right _ hlaT)
    dsimp only at this
    unfold Apart at this ⊢; omega
  have apB : ∀ b ∈ s.hk.block lanesBytes, Apart c.la 16 b.1 b.2 := fun b hb ↦ by
    have := hcross (c.la, 24) (by simp [Ctx.fixedRegs]) b (hblk b hb)
    dsimp only at this
    unfold Apart at this ⊢; omega
  have apSB : ∀ b ∈ s.hk.block lanesBytes,
      Apart (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) b.1 b.2 := fun b hb ↦ by
    have := H1.stack.1 b (List.mem_append_left _ (hblk b hb))
    unfold Apart at this ⊢; omega
  have hpwB : (s.hk.block lanesBytes).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    unfold VecHdr.block; split <;> simp
  unfold GrowOnePreFor
  rw [hrdi]
  refine ⟨(by call_rule hdf), P.rt, ⟨H1.lanes.1, H1.lanes.2.1⟩, lanesCap_of_held H1 P.rt.2.2.1.2.2,
    fun b hb ↦ H1.live b (hblk b hb), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · dsimp only at hnwL ⊢; unfold NoWrap at hnwL ⊢; omega
    · unfold stackRegion NoWrap; rw [e, hRS]; omega
    · exact H1.disj.1 r (List.mem_append_right _ (hblk r hr))
  · simp only [stackRegion, e, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨apS, apB⟩, apSB, hpwB⟩
  · rintro p ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact H1.notOwned p ⟨_, hlaR, inRange_mono (by omega) hp⟩
  · exact fun l hl i hi hin ↦ H1.got _ hlaR l hl i hi (inRange_mono (by omega) hin)

end

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.On.lanesGrowPre

/-! ## The push -/

open ProverAsm.Statement.RawVec (GrowOnePostFor)
open ProverX64V3Clmul.Execute.ExecuteMem (code)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load slot_above local_above not_leafW_ret)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverAsm.Model.Execute (keccakReads keccakInputOf maxCells)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

/-- **At the inlined `keccak_f`** (4237), the op entered at `m0` in `s0`: as `InputDone`, the loop
at `s` with the lanes `lanes` pushed on the steps (`keccak_steps.push`, its header and block the
runtime's to change). -/
structure PushDone [Host] (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out : Nat) (lanes : KeccakState) (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  same : s.r = s0.r ∧ s.ks = s0.ks.push lanes ∧ s.es = s0.es ∧ s.rh = s0.rh
  words : ∀ w ∈ kWords c s0, WordAt m.dmem (c.slot w.1) w.2.1 w.2.2
  ent : EntSlots c offs f pb m.dmem
  out : WordAt m.dmem (c.slot 2080) 8 out
  pb : WordAt m.dmem (c.slot 1296) 8 pb
  reads : keccakReads s0.mem (kcells offs s0.r.fp) = .ok (readLimbs s0.mem offs s0.r.fp, s.mem)
  input : keccakInputOf f (readLimbs s0.mem offs s0.r.fp) = some lanes
  at464 : ∀ i (h : i < 25), WordAt m.dmem (c.slot (464 + 8 * i)) 8 lanes[i].toNat
  at752 : ∀ i (h : i < 25), WordAt m.dmem (c.slot (752 + 8 * i)) 8 lanes[i].toNat
  bound : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + 17 ∧
    s0.r.steps < ProverAsm.Model.Execute.maxSteps
  inr : ∀ i < 17, cellOf offs s0.r.fp i < maxCells
  fill : WordAt m.dmem (c.slot 2072) 8
    (ProverAsm.Model.Execute.keccakFill f (readLimbs s0.mem offs s0.r.fp)).lane.toNat
  cn : ∀ i < 30, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 ((rcOf s0.mem offs s0.r.fp).getD i 0)

end

public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **The push** (4217, `wLp`): from the loop's state `s` at `m`, at the push's state (`LanesAt`,
RBX the steps' count, the lanes at `464(%rsp)`): at 4237 the loop with the lanes pushed, a `Step`
from `m`, the locals and the frame from `R` kept. -/
theorem push_at (hpl : Placed ExecuteMem.code k) {s : LS} {m : MachineData} (hon : On c s L m)
    {st : MachineState} {σ' : RtState} {hk' : VecHdr} (hA : LanesAt c s m st.data σ' hk')
    (hpc : st.pc = Host.addrOf (k + 4217)) (hrbx : reg st.data .rbx = BitVec.ofNat 64 s.ks.size)
    {lanes : KeccakState}
    (h464 : ∀ i (hi : i < 25), WordAt st.data.dmem (c.slot (464 + 8 * i)) 8 lanes[i].toNat)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4237) →
      On c { s with σ := σ', ks := s.ks.push lanes, hk := hk' } L st'.data →
      Step c s { s with σ := σ', ks := s.ks.push lanes, hk := hk' } [] m st'.data →
      KeepsLocals c false m st'.data →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnwF := hon.frame_noWrap
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hFrF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnwLa : NoWrap c.la 24 := hon.fixed_noWrap hLaF
  obtain ⟨-, hlive, hmapB, hnwB, hapB⟩ := hon.lanesAt_block hA
  have hroom := hA.room
  have hL : lanesBytes = 200 := rfl
  have hle : lanesBytes * s.ks.size + 200 ≤ lanesBytes * hk'.cap.toNat := by rw [hL]; omega
  have h63 : lanesBytes * hk'.cap.toNat < 2 ^ 63 := Nat.lt_trans (hA.frame.2.2.1.2.2 _ hlive).2.2.2.1 (by decide)
  set elA := hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size) with helA
  have hmapE : Mapped st.data.dmem elA 200 := E3.sub_mapped hmapB hle
  have hnwE : NoWrap elA 200 := E3.sub_noWrap hnwB hle (by decide)
  have hapE : ∀ r ∈ c.fixedRegs, Apart elA 200 r.1 r.2 := fun r hr ↦
    E3.sub_apart hnwB hle (by decide) (hapB r hr)
  set env := c.env st.data [(elA, 200)] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf_mapped
    (fun r hr i hi ↦
      have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Hints.inRange_off0 hi
      hA.frame.kept_at (hon.held.mapped r hr i hi)
        (hon.held.notOwned _ ⟨r, List.mem_append_left _ hr, hin⟩)
        fun ⟨b, hb, hpb⟩ ↦ hon.held.fixed_not_block hr hin ⟨b, LS.mem_blocks.2.2.2.2 hb, hpb⟩)
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hmapE, hnwE⟩)
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact hapE)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hsl : KeepsSlots c m st.data := fun p hp ↦
    hA.above p (local_above (hl := false) hnwF (.inl hp))
  have hb4 : env.regions[4]? = some (c.la, 24) := rfl
  have hb5 : env.regions[5]? = some (elA, 200) := rfl
  have hbase5 : env.base 5 = elA := E1.env_base5
  have hptr : env.load 4 8 8 = BitVec.ofNat 64 hk'.ptr.toNat := la_load hA.hdr.2.1
  have hm : Match env sLanePush st.data := hon.handler_match_at hA.rsp hsl (by simp) (by simp)
    (by simp) (by simp) fun q hq ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (env.load 4 8 8)
          (BinOp.apply .mul .W64 (reg st.data .rbx) (BitVec.ofNat 64 200)) =
        env.base 5 + BitVec.ofInt 64 0
      rw [hptr, hrbx, hbase5]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_mul_ofNat,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.mul_comm s.ks.size 200]
  obtain ⟨hww, hrspS, hlenS, helS⟩ := lp_leaf
  refine walk_then hpl lp_eq hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st.data.dmem st1.data.dmem (limW env [(4, 16, 24), (5, 0, 200)]) :=
    hm1.sameOutside_within hwf hww
  have hrsp1 : rspOf st1.data = c.R := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrspS]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hdf1 : st1.data.df = false := hm1.df.trans hA.df
  -- What the push changed: the length and the element.
  have hdiff : ∀ p, st1.data.dmem.get? p ≠ st.data.dmem.get? p → InRange (c.la + 16#64) 8 p ∨
      InRange elA lanesBytes p := by
    intro p hp
    by_contra hno
    refine hp (hs1 p fun hw ↦ hno ?_)
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb4, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ((inRange_off_iff (M := 24) (o := 16) (N := 8) hnwLa (by decide)).2
        ⟨by simpa using h1, by simp at h2 ⊢; omega⟩)
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ((inRange_nw_iff hnwE).2 ⟨by simpa using h1, by simpa using h2⟩)
  -- The length's word.
  have hlen : WordAt st1.data.dmem (c.la + 16#64) 8 (s.ks.size + 1) := by
    have hB := hm1.bytesAt_write hb4 (o := 16) (n := 8) (by decide) fun i hi ↦ by
      have := List.all_eq_true.mp hlenS i (List.mem_range.mpr hi)
      simpa only [decide_eq_true_eq] using this
    have hv : ((Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env).toNat = s.ks.size + 1 := by
      show (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1)).toNat = _
      rw [hrbx]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : s.ks.size < 2 ^ 63 := by rw [hL] at h63; omega
      omega
    rw [← hv]
    exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
      have := hB i (by simpa using hi)
      simpa using this
  -- The element's words.
  have hel : ∀ i (hi : i < 25), WordAt st1.data.dmem
      (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size + 8 * i)) 8 lanes[i].toNat := by
    intro l hl
    have hB := hm1.bytesAt_write hb5 (o := 8 * l) (n := 8) (by omega) fun t ht ↦ by
      have := List.all_eq_true.mp (List.all_eq_true.mp helS l (List.mem_range.mpr hl)) t
        (List.mem_range.mpr ht)
      simpa only [decide_eq_true_eq] using this
    have hv : ((Sym.load 0 (472 + 8 * l) 8).eval env).toNat = lanes[l].toNat := by
      show (env.load 0 (472 + 8 * l) 8).toNat = _
      rw [show 472 + 8 * l = 464 + 8 * l + 8 by omega, slot_load (h464 l hl), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    rw [← hv, ← add_ofNat_ofNat]
    exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
      have := hB i (by simpa using hi)
      simpa using this
  obtain ⟨hon', hstep, hkl⟩ := hon.of_lanesAt hA (lanes := lanes) hk1 hrsp1 hdf1 hdiff hlen hel
  refine cont st1 hpc1 hon' hstep hkl fun p hp ↦ ?_
  have hf : InRange (c.R - 8#64) frameBytes p := (hon.above_R hp).1
  have hkeep : st1.data.dmem.get? p = st.data.dmem.get? p := by
    by_contra hne
    rcases hdiff p hne with h1 | h1
    · exact not_inRange_of_apart (hon.fixed_apart (i := 0) (j := 4) (by decide) rfl rfl) hnwF
        hnwLa hf (Hints.inRange_sub (M := 24) (o := 16) (N := 8) (by decide) h1)
    · exact not_inRange_of_apart (hapE _ hFrF) hnwE hnwF h1 hf
  exact hkeep.trans (hA.above p hp)

/-- **From `keccak_input`'s `Ok` to the inlined `keccak_f`** (4217 with room, 4214 full, at
`InputDone`): `grow_one` if full (its contract `GrowOneAbortFor lanesGrowOneSym 200 8`), the push;
at 4237 `PushDone`, or a stop. -/
theorem push_ok (hpl : Placed ExecuteMem.code k)
    (hG : GrowOneAbortFor lanesGrowOneSym lanesBytes 8 c.rt c.S)
    {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) (hks : s0.ks.size ≤ 2 ^ 51) {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {st : MachineState}
    (hD : InputDone c s0 L m0 offs fl pb out lanes s st.data)
    (hpc : st.pc = Host.addrOf (k + 4217) ∧ s0.ks.size ≠ s0.hk.cap.toNat ∨
      st.pc = Host.addrOf (k + 4214) ∧ s0.ks.size = s0.hk.cap.toNat)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st', FailStop F st' → Eventually (step1 Host.exe) R st')
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 4237) →
      PushDone c s0 L m0 offs fl pb out lanes s' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := hD.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hfb : frameBytes = 2696 := rfl
  obtain ⟨hsr, hsks, hses, hsrh, hshk⟩ := hD.same
  -- The end: from the push's results, `PushDone`.
  have fin : ∀ {σ' : RtState} {hk' : VecHdr} (st' : MachineState),
      st'.pc = Host.addrOf (k + 4237) →
      On c { s with σ := σ', ks := s.ks.push lanes, hk := hk' } L st'.data →
      Step c s { s with σ := σ', ks := s.ks.push lanes, hk := hk' } [] st.data st'.data →
      KeepsLocals c false st.data st'.data →
      (∀ p, InRange c.R walkFrame p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually (step1 Host.exe) R st' := by
    intro σ' hk' st' hpc' hon' hstep hkl hab
    have keepW : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
      fun hle hn hw ↦ wordAt_keep hw fun p hp ↦ hab p (slot_above hnw hle hn hp)
    have hent := hD.ent
    refine hgo st' _ hpc'
      ⟨hon', Step.trans h0 hon hD.step hstep, fun p hp ↦ (hkl p (.inl hp)).trans (hD.keeps p hp),
        ⟨hsr, congrArg (·.push lanes) hsks, hses, hsrh⟩, fun w hw ↦ ?_,
        ⟨fun i hi ↦ keepW (by omega) (by omega) (hent.offs i hi), keepW (by decide) (by decide)
          hent.flags, keepW (by decide) (by decide) hent.w1344,
          keepW (by decide) (by decide) hent.w1348⟩,
        keepW (by decide) (by decide) hD.out, keepW (by decide) (by decide) hD.pb, hD.reads,
        hD.input, fun i hi ↦ keepW (by omega) (by decide) (hD.at464 i hi),
        fun i hi ↦ keepW (by omega) (by decide) (hD.at752 i hi), hD.bound, hD.inr,
        keepW (by decide) (by decide) hD.fill, fun i hi ↦ keepW (by omega) (by omega) (hD.cn i hi)⟩
    obtain ⟨h1, h2, h3⟩ := kWords_lay c s0 w hw
    exact keepW (by omega) h2 (hD.words w hw)
  rcases hpc with ⟨hpc, hne⟩ | ⟨hpc, hfull⟩
  · -- Room: the push.
    have hroom : s.ks.size < s.hk.cap.toNat := by
      have := H.lanes.2.2.2
      rw [hsks, hshk] at this ⊢
      omega
    exact push_at hpl hon (hon.lanesAt_room hroom) hpc (by rw [hsks]; exact hD.rbx) hD.at464
      fun st' hpc' hon' hstep hkl hab ↦ fin st' hpc' hon' hstep hkl hab
  · -- Full: `grow_one`, then the push.
    have hfull' : s.ks.size = s.hk.cap.toNat := by rw [hsks, hshk]; exact hfull
    set env := c.env st.data [] [] (Host.addrOf (k + 4217)).toBitVec with henv
    have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
    have hm : Match env sNone st.data := hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    obtain ⟨hww, hff, hrspS, hrdiS, hrbxS⟩ := lg_leaf
    refine walk_then hpl lg_eq hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
    obtain ⟨hsl, hce⟩ := hon.spillLeaf_of_match hwf hm1 hrspS hww hff
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm1.df.trans hon.df)
    have hs1 : SameOutside st.data.dmem st1.data.dmem (limW env [(0, 0, 8)]) :=
      hm1.sameOutside_within hwf hww
    have hab1 : ∀ p, InRange c.R walkFrame p → st1.data.dmem.get? p = st.data.dmem.get? p :=
      fun p hp ↦ hs1 p (not_leafW_ret hnw hp)
    have hrdi : reg st1.data .rdi = c.la := (hm1.regs .rdi _ hrdiS).trans
      ((eval_ptr (c.env_base_fixed st.data [] [] _ (j := 4) (r := (c.la, 24)) rfl) 0).trans (by simp))
    have hrbx1 : reg st1.data .rbx = reg st.data .rbx := hm1.regs .rbx _ hrbxS
    have hok1 := hon.spills_ok (ex := []) (ret := (Host.addrOf (k + 4217)).toBitVec) hff
    have hpre := hon.lanesGrowPre hce.1 hce.2 (hm1.kept_ro hwf) hs1
      (fun p hp ↦ ⟨(hok1 p hp).1.1, (hok1 p hp).1.2.1⟩) hrdi
    refine call_leafS hpc1 (hG s.σ s.hk) ⟨hpre, .of_lt (by decide) (by rw [← hfull', hsks]; exact hks)⟩
      (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h ↦ hstop st' (.inl h)
    have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce.1]; exact BitVec.sub_add_cancel _ _
    have hpost' := hpost
    obtain ⟨_, _, hrt2, -⟩ := hpost'
    obtain ⟨σ', hk', hA⟩ := hon.lanesAt_grow hsl hab1 hce hrdi hfull' hpost hrsp2'
    have hrbx2 : reg st2.data .rbx = BitVec.ofNat 64 s.ks.size :=
      (hrt2.1.1 .rbx rfl).trans (hrbx1.trans (by rw [hsks]; exact hD.rbx))
    exact push_at hpl hon hA hpc2 hrbx2
      (fun i hi ↦ wordAt_keep (hD.at464 i hi) fun p hp ↦
        hA.above p (slot_above hnw (o := 464 + 8 * i) (by omega) (by decide) hp))
      fun st' hpc' hon' hstep hkl hab ↦ fin st' hpc' hon' hstep hkl hab

/-- **The rounds' precondition at 4237** (`RoundsPre`): the frame and the round constants mapped,
apart, the constants in place (`KeccakConsts`), the lanes at `752(%rsp)`. -/
theorem PushDone.roundsPre {s0 : LS} {m0 : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {m : MachineData}
    (hP : PushDone c s0 L m0 offs fl pb out lanes s m) : Rounds.RoundsPre m lanes := by
  have hon := hP.on
  have H := hon.held
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hrc : ((addrOf ProverAsm.Statement.Keccak.rcLabel, 192) : Region) ∈ roData := by
    simp [roData, keccakRoLabels_eq]
  obtain ⟨hmrc, hnwrc, -⟩ := H.roOk _ hrc
  refine ⟨?_, ?_, hmrc, hnwrc, ?_, rcWords_of_rcAt H.wconsts.2.2.2.2.1.2.1, fun i hi ↦ ?_⟩ <;>
    rw [hon.rsp]
  · exact H.mapped _ List.mem_cons_self
  · exact hon.frame_noWrap
  · exact H.ro _ hFr _ hrc
  · rw [show 760 + 8 * i = (752 + 8 * i) + 8 by omega, slot_eq]
    exact hP.at752 i hi

omit [Host] in
/-- The rounds' frame ranges are an op handler's spills (`slotFree`). -/
theorem rounds_slotFree : slotFree [] Rounds.lim0 = true := by decide

/-- **After the inlined `keccak_f`** (4718), from `PushDone` at `m`: the loop at `s`, a `Step` from
the op's entry `m0`, the fixed locals kept, the slots `752 + 8 i` the permuted lanes, and every
frame word off the rounds' ranges (`Rounds.lim0`) as at `m`. -/
structure RoundsDone (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (offs : List Nat)
    (f : KeccakFlags) (pb out : Nat) (lanes : KeccakState) (s : LS) (m d : MachineData) : Prop where
  done : PushDone c s0 L m0 offs f pb out lanes s m
  on : On c s L d
  step : Step c s0 s [] m0 d
  keeps : KeepsSlots c m0 d
  at752 : ∀ i (h : i < 25), WordAt d.dmem (c.slot (752 + 8 * i)) 8
    (LeanVM.Semantics.keccakF1600 lanes)[i].toNat
  keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
    Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
    WordAt m.dmem (c.slot o) n v → WordAt d.dmem (c.slot o) n v

/-- **The rounds' frame writes keep the loop's state** (`PushDone`'s machine `m`): they are in `Rounds.lim0`, off what `Held` reads and the fixed locals. -/
theorem PushDone.after {s0 : LS} {m0 : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {m : MachineData}
    (hP : PushDone c s0 L m0 offs fl pb out lanes s m) {d : MachineData} (hrsp : rspOf d = rspOf m) (hdf : d.df = m.df) (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (Rounds.Wr (rspOf m - 8#64))) : On c s L d := by
  have hon := hP.on
  have hnw := hon.frame_noWrap
  rw [hon.rsp] at hs hrsp
  set env := c.env m [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hq0 : ∀ q ∈ Rounds.lim0, q.1 = 0 := by decide
  -- The rounds' writes, as the leaf's ranges of region `0`.
  have hW : ∀ p, Rounds.Wr (c.R - 8#64) p → limW env Rounds.lim0 p := by
    rintro p ⟨q, hq, h1, h2⟩
    exact ⟨q, hq, _, _, by rw [hq0 q hq]; exact hb0, h1, h2⟩
  have hok := hon.spills_okS (ex := []) (ret := 0) rounds_slotFree
  have hs' : SameOutside m.dmem d.dmem (limW env Rounds.lim0) := fun p hp ↦
    hs p fun hw' ↦ hp (hW p hw')
  exact hon.of_frame hrsp (hdf.trans hon.df) hk hs' hok

/-- **After the inlined `keccak_f`** (4718, `RoundsPost` from `PushDone`'s machine `m`): the
rounds wrote only their frame ranges (`Rounds.lim0`), off what `Held` reads and the fixed locals,
so `RoundsDone`. -/
theorem PushDone.afterRounds {s0 : LS} {m0 : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {m : MachineData}
    (h0 : On c s0 L m0) (hP : PushDone c s0 L m0 offs fl pb out lanes s m) {st' : MachineState}
    (hR : Rounds.RoundsPost m lanes st') :
    RoundsDone c s0 L m0 offs fl pb out lanes s m st'.data := by
  have hon := hP.on
  have hnw := hon.frame_noWrap
  obtain ⟨hrsp, hdf, hk, hs, hw⟩ := hR
  rw [hon.rsp] at hs hrsp hw
  set env := c.env m [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hq0 : ∀ q ∈ Rounds.lim0, q.1 = 0 := by decide
  -- The rounds' writes, as the leaf's ranges of region `0`.
  have hW : ∀ p, Rounds.Wr (c.R - 8#64) p → limW env Rounds.lim0 p := by
    rintro p ⟨q, hq, h1, h2⟩
    exact ⟨q, hq, _, _, by rw [hq0 q hq]; exact hb0, h1, h2⟩
  have hok := hon.spills_okS (ex := []) (ret := 0) rounds_slotFree
  have hs' : SameOutside m.dmem st'.data.dmem (limW env Rounds.lim0) := fun p hp ↦
    hs p fun hw' ↦ hp (hW p hw')
  refine ⟨hP, hon.of_frame hrsp (hdf.trans hon.df) hk hs' hok,
    Step.trans h0 hon hP.step (Step.of_fixed hon hk hs' fun p hp ↦ c.frame_or_name (hok p hp).1),
    fun p hp ↦ (hs' p fun hw' ↦ (hok p hw').2.2 hp).trans (hP.keeps p hp), fun i hi ↦ ?_,
    fun {o n v} hle hn hmiss hword ↦ ?_⟩
  · have := hw i hi
    rwa [show 760 + 8 * i = (752 + 8 * i) + 8 by omega, slot_eq] at this
  · -- A word off the rounds' ranges.
    refine hword.of_agree fun i hi ↦ hs' _ ?_
    rintro ⟨q, hq, b, sz, hb, h1, h2⟩
    have hp := slot_range hnw hle hn (Hints.inRange_off0 (b := c.slot o) hi)
    have hq' := List.all_eq_true.mp hmiss q hq
    rw [hq0 q hq, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
    omega

omit [Host] in
/-- The rounds' frame ranges miss the row's counts' slots. -/
theorem lim0_cnt : ∀ i < 30, Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ 2208 + 4 * i + 8) ||
    decide (2208 + 4 * i + 8 + 4 ≤ q.2.1)) = true := by
  decide

/-- **The row's counts' slots after the rounds**: the reads' counts (`rcOf`), then zeros. -/
theorem RoundsDone.cn {s0 : LS} {m0 : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {m d : MachineData}
    (hD : RoundsDone c s0 L m0 offs fl pb out lanes s m d) :
    ∀ i < 30, WordAt d.dmem (c.slot (2208 + 4 * i)) 4 ((rcOf s0.mem offs s0.r.fp).getD i 0) :=
  fun i hi ↦ hD.keep (by have : frameBytes = 2696 := rfl; omega) (by decide) (lim0_cnt i hi)
    (hD.done.cn i hi)

/-- **A walk's leaf from `RoundsDone`** that writes nothing, RSP `R`: `RoundsDone` at its machine,
the fixed locals kept. -/
theorem RoundsDone.quiet {s0 : LS} {m0 : MachineData} {offs : List Nat} {fl : KeccakFlags}
    {pb out : Nat} {lanes : KeccakState} {s : LS} {m d d' : MachineData}
    (h0 : On c s0 L m0) (hD : RoundsDone c s0 L m0 offs fl pb out lanes s m d)
    {ex : List Region} {ret : BitVec 64} (hwf : (c.env d ex [] ret).WFRo)
    {S : SState} (hm : Match (c.env d ex [] ret) S d') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hw : writesWithin S [] = true) :
    RoundsDone c s0 L m0 offs fl pb out lanes s m d' := by
  have hF : frameBytes = 2696 := rfl
  obtain ⟨hon', hkl, hstep⟩ := hD.on.leaf hwf hm hrsp hw (hl := false) (by decide)
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      WordAt d.dmem (c.slot o) n v → WordAt d'.dmem (c.slot o) n v :=
    fun hle hn hword ↦ hD.on.slot_kept hwf hm hw (by simp) hle hn (by simp) hword
  exact ⟨hD.done, hon', Step.trans h0 hD.on hD.step hstep,
    fun p hp ↦ (hkl p (.inl hp)).trans (hD.keeps p hp),
    fun i hi ↦ keep (by omega) (by decide) (hD.at752 i hi),
    fun hle hn hmiss hword ↦ keep hle hn (hD.keep hle hn hmiss hword)⟩
end

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.E5.Pre.push_ok
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.E5.Pre.PushDone.roundsPre
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.E5.Pre.PushDone.afterRounds
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.E5.Pre.RoundsDone.quiet

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
