module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvKit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
public import ProverAsm.Runtime.Bytes

/-!
# A call on the `Mem` that writes a result, from `segments::run`'s merge (x86-64)

`Merge/MemBack.lean` for `Mem::conflict` and `Mem::spread`, which write an `ExecError`'s 104 bytes at
`R + 1024` and may return a new block `eb` (the error's site):

- `errArgs`: their arguments (`ErrArgs`) from the cut's facts, the word at any `R + w` below the result;
- `memErrBack`: what such a call leaves. `MemBack` is stated at the returned memory with the result's
  bytes put back (`d2`), so its lemmas about the frame hold as they are; the blocks kept are `rest ++ eb`;
- `memErrBackOk`: the same without a new block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegWalk (errBytes WordE OutOk NewErrAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Nums)

public section

/-- **An error owns at most one block.** -/
theorem newErr_length {d : DataMem} {out : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d out f pc eb) : eb.length ≤ 1 := by
  obtain ⟨cap, ptr, -, -, -, h | h, -⟩ := h
  · rw [h.2]; exact Nat.zero_le _
  · rw [h.2]; exact Nat.le_refl _

/-- **`n` bytes put back**: memory `d` with the bytes from `a` as in `d0`, where they are mapped. -/
theorem exists_putBack (d0 d : DataMem) {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hm : ∀ q, InRange a n q → (d0.get? q).isSome) :
    ∃ d2 : DataMem, (∀ q, ¬ InRange a n q → d2.get? q = d.get? q) ∧
      ∀ q, InRange a n q → d2.get? q = d0.get? q := by
  refine ⟨writeBytes d a (fun i ↦ (d0.get? (a + BitVec.ofNat 64 i)).getD 0) n, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [get?_writeBytes _ _ _ _ _ hn]
    exact ite_eq_right hq
  · rw [get?_writeBytes _ _ _ _ _ hn]
    refine (ite_eq_left hq).trans ?_
    have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm q hq)
    rw [hb]
    rfl

variable [Host] {c : Ctx} {σ : RtState} {hm : MemHdrs} {x x' : Mem GPow} {tb : Option GPowHdr}
  {lv rest eb : List Region} {d : DataMem} {p : BitVec 64} {o n : Nat}

/-! ## A slot of the frame -/

theorem slot_toNat (hso : Sofar c σ lv tb d) (ho : o ≤ 2440) :
    (c.R + BitVec.ofNat 64 o).toNat = (rspOf c.m0).toNat - 2440 + o := by
  obtain ⟨-, -, hR, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), hR]

theorem slot_noWrap (hso : Sofar c σ lv tb d) (hon : o + n ≤ 2440) :
    NoWrap (c.R + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, -, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2 ⊢
  rw [slot_toNat hso (by omega)]
  omega

omit [Host] in
/-- `s` bytes that end at `r` do not pass `M`. -/
private theorem below_le {r s M : Nat} (h1 : s ≤ r) (h2 : r + 8 ≤ M) : r - s + s ≤ M := by omega

/-- A slot's byte is on the call's scratch stack. -/
theorem slot_scratch (hso : Sofar c σ lv tb d) (hon : o + n ≤ 2440)
    (hp : InRange (c.R + BitVec.ofNat 64 o) n p) : scratch c.m0 (c.S + segRunFrame) p := by
  obtain ⟨hsb, -, -, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (slot_noWrap hso hon), slot_toNat hso (by omega)] at hp
  unfold NoWrap at h2
  show InRange c.sb (c.S + segRunFrame) p
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; exact below_le h1 h2), hsb]
  omega

/-- What is apart from the call's stack is apart from a slot. -/
theorem slot_apart (hso : Sofar c σ lv tb d) (hon : o + n ≤ 2440) {a : BitVec 64} {k : Nat}
    (h : Apart a k (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    Apart (c.R + BitVec.ofNat 64 o) n a k := by
  obtain ⟨hsb, -, -, h1, -⟩ := hso.toNats
  have hn := segRunFrame_eq
  have hsb' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat =
    (rspOf c.m0).toNat - (c.S + segRunFrame) := hsb
  unfold Apart at h ⊢
  rw [hsb'] at h
  rw [slot_toNat hso (by omega)]
  omega

/-- **A slot may hold a callee's result or argument.** -/
theorem slot_outOk {m : MachineData} (hso : Sofar c σ lv tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    (hon : o + n ≤ 2440) : OutOk σ m (c.S + walkFrame) (c.R + BitVec.ofNat 64 o) n := by
  have hs : ∀ {q}, InRange (c.R + BitVec.ofNat 64 o) n q → scratchRet c.m0 (c.S + segRunFrame) q :=
    fun h ↦ scratchRet_of_scratch (slot_scratch hso hon h)
  refine ⟨fun i hi ↦ hso.stack_mapped (hs (inRange_off0 hi)),
    slot_noWrap hso hon, ?_, fun l hl i hi hin ↦ hso.rtPre.2.2.2.2.2 l hl i hi (hs hin), ?_⟩
  · rintro q ⟨r, hr, hin⟩
    rw [List.mem_singleton] at hr
    subst hr
    exact hso.rtPre.2.2.2.1 q (hs hin)
  · obtain ⟨hsb, -, -, h1, -⟩ := hso.toNats
    have hn := segRunFrame_eq
    rw [hrsp, c.callStk_base]
    unfold Apart
    rw [hsb, slot_toNat hso (by omega)]
    omega

/-! ## The arguments -/

/-- **`Mem::conflict`'s and `Mem::spread`'s arguments at the merge**: the result at `R + 1024`, the
word at `R + w`, below it; the rest as `memCallPre`. The program's sites are the plan's (`RunEnv.shared`). -/
theorem errArgs {m : MachineData} {v : E} {w : Nat} (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem)
    (henv : RunEnv c σ tb m.dmem) (hM : MemHeld σ m.dmem c.ma hm x tb)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) (hrsp : rspOf m = c.R - 8#64)
    (hdi : reg m .rdi = c.R + 1024#64) (hcx : reg m .rcx = c.R + BitVec.ofNat 64 w) (hw : w + 24 ≤ 1024)
    (hv : WordE m.dmem (c.R + BitVec.ofNat 64 w) v) :
    ErrArgs σ (c.S + walkFrame) c.ma hm x tb v m := by
  have hE : errBytes = 104 := rfl
  have hN : Nums c := Nums.of_stackOk hso.rtPre.1
  have hoE : 1024 + errBytes ≤ 2440 := by decide
  have hoW : w + 24 ≤ 2440 := by omega
  have hreg : ∀ r ∈ memRegions c.ma hm x, Apart r.1 r.2
      (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hso.objsOff _ (by simp [objRegions])
    · exact hso.stackLive r (hM.live r hr).1
  have htab : ∀ {o n : Nat}, o + n ≤ 2440 → OffTable tb [(c.R + BitVec.ofNat 64 o, n)] :=
    fun hon r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨slot_apart hso hon henv.table.2.1, fun g e b hb ↦
        slot_apart hso hon (henv.table.2.2 g e b hb)⟩
  obtain ⟨hl, hf, hfa⟩ := henv.consts.1
  obtain ⟨ph, hsh, hpw⟩ := henv.shared
  unfold ErrArgs
  rw [hdi, hcx]
  refine ⟨slot_outOk hso hrsp hoE, slot_outOk hso hrsp hoW,
    fun r hr ↦ ⟨slot_apart hso hoE (hreg r hr), slot_apart hso hoW (hreg r hr)⟩,
    htab hoE, htab hoW, fun h0 ↦ (slot_apart hso hoE (hes h0)).symm, ?_, fun r hr ↦ ?_,
    (slot_apart hso hoE henv.consts.2.2.1.2.1).symm, hv,
    ⟨henv.errConsts.1.1, fun r hr ↦ hN.constArea_callee hrsp (henv.errConsts.1.2 r hr)⟩,
    fun q ↦ c.K.reads q ∨ InRegions errConstRegions q, ⟨ph.program, hpw, fun d' hag ↦
      have hsh' := c.K.shared_frame _ d' _ _ _ _ hsh fun q hq ↦ hag q (.inl hq)
      ⟨c.K.shared_sites _ _ _ _ _ hsh', fun q hq ↦ .inl (c.K.shared_sitesReads _ _ _ _ _ hsh' q hq)⟩⟩,
    fun q hq ↦ .inr hq, fun q hq ↦ ?_⟩
  · have h1 := slot_toNat hso (o := 1024) (by decide)
    have h2 := slot_toNat hso (o := w) (by omega)
    unfold Apart
    rw [h1, h2]
    omega
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨fun l hlm ↦ (slot_apart hso hoE (hl l hlm).2.2.2.1).symm, (slot_apart hso hoE hfa.2.1).symm,
      (slot_apart hso hoE hf.2.1.2.2.1).symm⟩
  · have hro : RoByte c q := hq.elim (fun h ↦ .inr (.inl h)) fun ⟨r, hr, hin⟩ ↦
      .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), hin⟩
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := quiet_ro hso hro
    exact ⟨h1, h2, h4, fun h ↦ (hso.ro_quiet hro).2.2.1 (scratchRet_of_scratch (slot_scratch hso hoE h)),
      fun h ↦ h3 (c.callStk_of_scratchRet hrsp h), h5⟩

/-! ## The return -/

/-- **The runtime and the blocks after a call that writes a result at `R + 1024`** and may return a new block `eb`, from
its postcondition: `Sofar` with the `Mem`'s new blocks and `eb`, those pairwise apart, a byte that was quiet before the
call the same off the result and in no new block, the pool in place. -/
private theorem errRan (hL : Layout c) {m m' : MachineData} {ret : MemHdrs → MachineData → Prop}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (heb : ∀ hm', ret hm' m' → eb.length ≤ 1 ∧ ∀ b ∈ eb, b ∉ hm'.blocks x')
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (InRange (c.R + 1024#64) errBytes) eb ret m m')
    (hh : HoleKept m m') :
    m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      RtPostRel c.rt (c.S + walkFrame) σ σ'
        (fun q ↦ MemW c.ma hm x q ∨ InRange (c.R + 1024#64) errBytes q ∨ TableMem tb' q) (InRegions (hm.blocks x))
        m m' ∧ MemKept c.ma m m' ∧ MemHeld σ' m'.dmem c.ma hm' x' tb' ∧
      (hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) ∧
      (∀ b ∈ σ.live, b ∉ hm.blocks x → b ∈ σ'.live) ∧ (∀ b ∈ hm'.blocks x' ++ eb, b ∈ σ'.live) ∧
      Sofar c σ' (rest ++ (hm'.blocks x' ++ eb)) tb' m'.dmem ∧ Disjoint (hm'.blocks x' ++ eb) ∧
      (∀ q, MemQuiet c σ tb hm x m.dmem q → ∀ b ∈ hm'.blocks x' ++ eb, ¬ InRange b.1 b.2 q) ∧
      (∀ q, MemQuiet c σ tb hm x m.dmem q →
        (¬ InRange (c.R + 1024#64) errBytes q → m'.dmem.get? q = m.dmem.get? q) ∧ Good σ' m'.dmem q ∧
          ¬ TableMem tb' q ∧ ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live ∧ b ∉ hm.blocks x) ∧
      ((∀ i < 8, m'.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i) = m.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i)) →
        SiteAt c σ tb (hm.blocks x ++ rest) m.dmem → SiteAt c σ' tb' (rest ++ (hm'.blocks x' ++ eb)) m'.dmem) ∧
      ret hm' m' := by
  obtain ⟨hdf, σ', hm', tb', hrt, hkept, hown, hheld, hts, hE, hls, hnew, htn, hret⟩ := hP
  obtain ⟨hlen, hebn⟩ := heb hm' hret
  have hoE : 1024 + errBytes ≤ 2440 := by decide
  have hstk : ∀ q, scratchRet m (c.S + walkFrame) q → c.callStk q := fun _ h ↦
    c.callStk_of_scratchRet hrsp h
  have hls' : LiveSwap σ σ' (hm.blocks x) ((hm'.blocks x' ++ eb) ++ tableNew tb tb') := fun b ↦
    (hls b).trans (or_congr Iff.rfl (by simp only [List.mem_append]; tauto))
  have hnewAll : ∀ b ∈ (hm'.blocks x' ++ eb) ++ tableNew tb tb', b ∈ hm.blocks x ∨
      Handed (c.S + walkFrame) σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hnew b) fun h ↦ .inr (htn b h).1
  have hla := hrt.2.2.1
  have hliveN : ∀ b ∈ (hm'.blocks x' ++ eb) ++ tableNew tb tb', b ∈ σ'.live := fun b hb ↦
    (hls' b).2 (.inr hb)
  have hpwE : eb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    match eb, hlen with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  have hdE : Disjoint (hm'.blocks x' ++ eb) :=
    ⟨fun r hr ↦ (hla.2.2 r (hliveN r (List.mem_append_left _ hr))).2.1,
      List.pairwise_append.mpr ⟨(List.pairwise_cons.mp hheld.disj.2).2, hpwE, fun a ha b hb ↦
        apart_of_ne hla.2.1 (hliveN a (List.mem_append_left _ (List.mem_append_left _ ha)))
          (hliveN b (List.mem_append_left _ (List.mem_append_right _ hb)))
          fun e ↦ hebn b hb (e ▸ ha)⟩⟩
  have hd2 := tableNew_disj (tb := tb) hheld.table
  have hdisj : Disjoint ((hm'.blocks x' ++ eb) ++ tableNew tb tb') :=
    ⟨fun r hr ↦ (hla.2.2 r (hliveN r hr)).2.1,
      List.pairwise_append.mpr ⟨hdE.2, hd2.2, fun a ha b hb ↦ by
        rcases List.mem_append.mp ha with ha' | ha'
        · obtain ⟨g, hg, hbg⟩ := of_mem_tableNew hb
          exact (hheld.offTable a (List.mem_cons_of_mem _ ha')).2 g hg b hbg
        · exact apart_of_ne hla.2.1 (hliveN a (List.mem_append_left _ ha))
            (hliveN b (List.mem_append_right _ hb)) fun e ↦ (htn b hb).2 (e ▸ ha')⟩⟩
  have hGw : ∀ q, MemW c.ma hm x q ∨ InRange (c.R + 1024#64) errBytes q ∨ TableMem tb' q →
      Wable c (hm.blocks x ++ rest) q ∨ TableMem tb' q := fun q hq ↦ by
    rcases hq with ⟨r, hr, hin⟩ | ho | ht
    · refine .inl (.inr ⟨r, ?_, hin⟩)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (by simp [objRegions])
      · exact List.mem_append_right _ (List.mem_append_left _ hr)
    · exact .inl (.inl (slot_scratch hso hoE ho))
    · exact .inr ht
  have hsc : ∀ q, scratch m (c.S + walkFrame) q → scratch c.m0 (c.S + segRunFrame) q := fun q h ↦
    c.call_scratch (hstk q (scratchRet_of_scratch h))
  have hsof : Sofar c σ' (rest ++ (hm'.blocks x' ++ eb)) tb' m'.dmem :=
    hso.swapT hL rfl (S' := c.S + walkFrame) (fun q h ↦ scratchRet_of_scratch (c.call_scratch (hstk q h))) hsc hGw
      htb0 hrest hts hheld.table hso.tabReads hrt hown hh hdisj hnewAll hls'
  have hnoAll : ∀ q, MemQuiet c σ tb hm x m.dmem q →
      ∀ b ∈ (hm'.blocks x' ++ eb) ++ tableNew tb tb', ¬ InRange b.1 b.2 q := by
    rintro q ⟨⟨h1, h2⟩, -, h4, -⟩ b hb hin
    have hnb : ¬ InRegions (hm.blocks x) q := fun ⟨r, hr, hin⟩ ↦
      h4 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    rcases hnewAll b hb with h | h
    · exact hnb ⟨b, h, hin⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      rcases (h.2.2 i hi).1 with h | h | h
      · exact h1 h
      · exact isSome_isNone h2 h
      · exact hnb h
  refine ⟨hdf, σ', hm', tb', hrt, hkept, hheld, hE, fun b hb hn ↦ (hls b).2 (.inl ⟨hb, hn⟩),
    fun b hb ↦ hliveN b (List.mem_append_left _ hb), hsof, hdE,
    fun q hq b hb ↦ hnoAll q hq b (List.mem_append_left _ hb), fun q hq ↦ ?_,
    fun h64 hs ↦ hs.swapT hL hso hsof hsc hGw hts hrt hown hnewAll hls' h64, hret⟩
  have hno := hnoAll q hq
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hq
  have hnb : ¬ InRegions (hm.blocks x) q := fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  have ht : ¬ TableMem tb' q := by
    rintro (h | ⟨g, e, y, hy, hin⟩)
    · exact h5 (.inl h)
    by_cases hs : tb.isSome
    · exact h5 (.inr ⟨g, (hts hs).symm.trans e, y, hy, hin⟩)
    · exact hno y (List.mem_append_right _ (by
        rw [Option.not_isSome_iff_eq_none.mp hs, e]
        exact hy)) hin
  refine ⟨fun ho ↦ hrt.2.2.2.1 q fun hR ↦ ?_, ⟨fun ho ↦ ?_, hrt.1.2 q (fun h ↦ h.elim h1 hnb) h2⟩, ht,
    fun b hb hin ↦ ((hls' b).1 hb).elim id fun h ↦ absurd hin (hno b h)⟩
  · rcases hR with hR | hR | (hR | hR | hR) | hR
    · exact h1 hR
    · exact h3 (hstk q (scratchRet_of_scratch hR))
    · exact h4 hR
    · exact ho hR
    · exact ht hR
    · exact isSome_isNone h2 hR
  · rcases hown q ho with h | h | h
    · exact h1 h
    · exact isSome_isNone h2 h
    · exact hnb h

/-- `IN_TASK`'s address, the frame's word `64`, is off the result. -/
private theorem inTask_off (hso : Sofar c σ lv tb d) {i : Nat} (hi : i < 8) :
    ¬ InRange (c.R + 1024#64) errBytes (c.R + 64#64 + BitVec.ofNat 64 i) := fun h ↦ by
  obtain ⟨u, hu, e⟩ := inRange_shift (a := c.R) (o := 1024) h
  have h1 := slot_toNat hso (o := 64 + i) (by omega)
  have hu' : u < 104 := hu
  have h2 := slot_toNat hso (o := 1024 + u) (by omega)
  rw [← e, BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, h1] at h2
  omega

/-- **What a call that writes a result at `R + 1024` leaves**, from its postcondition: `MemBack` at the
returned memory with the result's bytes put back (`d2`), with the error's block `eb` among the blocks
kept; `eb` live, apart from the `Mem`'s new blocks, in no byte that was quiet before the call; the pool in place. -/
theorem memErrBack (hL : Layout c) {m m' : MachineData} {ret : MemHdrs → MachineData → Prop}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) (hrsp : rspOf m = c.R - 8#64)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (heb : ∀ hm', ret hm' m' → eb.length ≤ 1 ∧ ∀ b ∈ eb, b ∉ hm'.blocks x')
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (InRange (c.R + 1024#64) errBytes) eb ret m m')
    (hh : HoleKept m m') :
    m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr) (d2 : DataMem),
      MemBack c σ σ' hm hm' x x' tb tb' (rest ++ eb) m.dmem d2 ∧
      (∀ q, ¬ InRange (c.R + 1024#64) errBytes q → m'.dmem.get? q = d2.get? q) ∧
      (∀ q, InRange (c.R + 1024#64) errBytes q → d2.get? q = m.dmem.get? q) ∧
      Kept d2 m'.dmem ∧
      (∀ b ∈ eb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, MemQuiet c σ tb hm x m.dmem q → ¬ InRange b.1 b.2 q) ∧
      Disjoint (hm'.blocks x' ++ eb) ∧
      (SiteAt c σ tb (hm.blocks x ++ rest) m.dmem → SiteAt c σ' tb' (rest ++ (hm'.blocks x' ++ eb)) m'.dmem) ∧
      ret hm' m' ∧
      RtPostRel c.rt (c.S + walkFrame) σ σ'
        (fun q ↦ MemW c.ma hm x q ∨ InRange (c.R + 1024#64) errBytes q ∨ TableMem tb' q) (InRegions (hm.blocks x))
        m m' := by
  obtain ⟨hdf, σ', hm', tb', hrt, hkept, hheld, hE, hlv, hliveN, hsof, hdE, hno, hqm, hsite, hret⟩ :=
    errRan hL hso hrsp htb0 hrest heb hP hh
  have hoE : 1024 + errBytes ≤ 2440 := by decide
  -- the result's bytes put back
  have hmO : ∀ q, InRange (c.R + 1024#64) errBytes q → (m.dmem.get? q).isSome := fun q hq ↦
    hso.stack_mapped (scratchRet_of_scratch (slot_scratch hso hoE hq))
  obtain ⟨d2, hoff, hon⟩ := exists_putBack m.dmem m'.dmem (a := c.R + 1024#64) (n := errBytes)
    (by decide) hmO
  have hk2 : Kept m'.dmem d2 := fun q hq ↦ by
    by_cases ho : InRange (c.R + 1024#64) errBytes q
    · rw [hon q ho]; exact hmO q ho
    · rw [hoff q ho]; exact hq
  have hk0 : KeptOff (fun q ↦ σ.own q ∨ InRegions (hm.blocks x) q) m.dmem d2 := fun q hn hq ↦ hk2 q (hrt.1.2 q hn hq)
  have hsof2 : Sofar c σ' (rest ++ eb ++ hm'.blocks x') tb' d2 := by
    refine Sofar.congr (hsof.write (W := InRange (c.R + 1024#64) errBytes)
      (fun q hq ↦ .inl (slot_scratch hso hoE hq)) hoff hk2) fun b ↦ ?_
    simp only [List.mem_append]
    tauto
  have hregs : ∀ r ∈ memRegions c.ma hm' x', Apart (c.R + 1024#64) errBytes r.1 r.2 := fun r hr ↦ by
    refine slot_apart hso hoE ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hso.objsOff _ (by simp [objRegions])
    · exact hsof.stackLive r (hheld.live r hr).1
  have hoffR := memHeld_out_off hheld (slot_noWrap hso hoE) hregs
    (fun h0 ↦ by
      obtain ⟨h1, h2⟩ := hE h0
      rw [h2]
      exact (slot_apart hso hoE (hes h1)).symm)
    (fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨slot_apart hso hoE henv.table.2.1, fun g e b hb ↦
        slot_apart hso hoE (hsof.stackLive b (table_live hheld.table e hb))⟩)
  have hheld2 : MemHeld σ' d2 c.ma hm' x' tb' := hheld.agree fun q hq ↦
    hoff q fun ho ↦ hq.elim (hoffR q ho).1 (hoffR q ho).2
  have h64 : ∀ i < 8, m'.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i) =
      m.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i) := fun i hi ↦
    (hqm _ (quiet_frame hL hso henv (inRange_off (show 64 + i < 2448 by omega)))).1 (inTask_off hso hi)
  refine ⟨hdf, σ', hm', tb', d2, ⟨hsof2, hheld2, fun _ hs ↦ ?_, hk0, fun q hq ↦ ?_, fun i h1 h2 ↦ ?_, hE, hlv,
      fun b hb q hq ↦ hno q hq b (List.mem_append_left _ hb)⟩,
    fun q hq ↦ (hoff q hq).symm, hon, fun q hq ↦ ?_,
    fun b hb ↦ have hb' := List.mem_append_right (hm'.blocks x') hb
      ⟨hliveN b hb', (hsof.apart.2.2 b (hliveN b hb')).2.2.2.2.1, fun q hq ↦ hno q hq b hb'⟩,
    hdE, hsite h64, hret, hrt⟩
  · refine ((hsite h64 (hs.sub fun b hb ↦ ?_)).write hL hsof (W := InRange (c.R + 1024#64) errBytes)
      (fun q hq ↦ .inl (slot_scratch hso hoE hq)) hoff hk2 fun i hi ↦ hoff _ (inTask_off hso hi)).sub fun b hb ↦ ?_
    · rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (List.mem_append_left _ hb)
    · simp only [List.mem_append] at hb ⊢
      tauto
  · obtain ⟨e1, ⟨g1, g2⟩, g3, g4⟩ := hqm q hq
    refine ⟨?_, ⟨g1, hk2 q g2⟩, g3, g4⟩
    by_cases ho : InRange (c.R + 1024#64) errBytes q
    · exact hon q ho
    · exact (hoff q ho).trans (e1 ho)
  · by_cases ho : InRange (c.R + 1024#64) errBytes (c.ma + BitVec.ofNat 64 i)
    · exact hon _ ho
    · exact (hoff _ ho).trans (hkept i (.inl ⟨h1, h2⟩))
  · by_cases ho : InRange (c.R + 1024#64) errBytes q
    · exact hsof.stack_mapped (scratchRet_of_scratch (slot_scratch hso hoE ho))
    · rwa [← hoff q ho]

/-- **The same without a new block** (`Mem::spread`'s `Ok`). -/
theorem memErrBackOk (hL : Layout c) {m m' : MachineData} {ret : MemHdrs → MachineData → Prop}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) (hrsp : rspOf m = c.R - 8#64)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (InRange (c.R + 1024#64) errBytes) [] ret m m')
    (hh : HoleKept m m') :
    m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr) (d2 : DataMem),
      MemBack c σ σ' hm hm' x x' tb tb' rest m.dmem d2 ∧
      (∀ q, ¬ InRange (c.R + 1024#64) errBytes q → m'.dmem.get? q = d2.get? q) ∧
      (∀ q, InRange (c.R + 1024#64) errBytes q → d2.get? q = m.dmem.get? q) ∧
      Kept d2 m'.dmem ∧ ret hm' m' ∧
      RtPostRel c.rt (c.S + walkFrame) σ σ'
        (fun q ↦ MemW c.ma hm x q ∨ InRange (c.R + 1024#64) errBytes q ∨ TableMem tb' q) (InRegions (hm.blocks x))
        m m' := by
  obtain ⟨hdf, σ', hm', tb', d2, hB, h1, h2, h3, -, -, -, h4, h5⟩ := memErrBack hL hso henv hes hrsp htb0
    hrest (fun _ _ ↦ ⟨Nat.zero_le _, fun _ h ↦ absurd h List.not_mem_nil⟩) hP hh
  rw [List.append_nil] at hB
  exact ⟨hdf, σ', hm', tb', d2, hB, h1, h2, h3, h4, h5⟩

end

#guard_axioms errArgs
#guard_axioms memErrBack
#guard_axioms memErrBackOk

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
