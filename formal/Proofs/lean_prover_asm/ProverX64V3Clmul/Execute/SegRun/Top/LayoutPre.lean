module

public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverAsm.Heavy

/-!
# The entry's address facts (x86-64)

`Layout.of_pre`: `Layout` from the call's precondition. Each writable base region is the frame, which is on the call's stack, or one of the caller's
objects; each other base region is made of bytes that are off the stack and that the call does not write (`NotW`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (image_static reads_static)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (KitImage)
open ProverX64V3Clmul.Runtime (addr_of_sub')
open ProverX64V3Clmul.Hints (ConstByte vtableLabel errnoSlot lookupLabels)

@[expose] public section

/-- **A byte that the call leaves alone**: data memory, off its stack, none of what it writes. -/
def NotW [Kraken.Labels] (c : Ctx) (q : BitVec 64) : Prop :=
  (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q

end

public section

variable [Host] {c : Ctx} {q : BitVec 64}

namespace LayoutPre

/-- A read-only byte of the call. -/
theorem ro_notW (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hp8 : ∀ q, InRange c.pl 8 q → ¬ WalkMem.WalkW c.m0 c.bl0 q) (hq : RoByte c q) : NotW c q ∧ ¬ c.σ0.own q := by
  rcases hq with hq | hq | hq
  · obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := image_static (d := c.m0.dmem) h hq
    exact ⟨⟨h2, h3, h4⟩, h1⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := reads_static (d := c.m0.dmem) h hq
    exact ⟨⟨h2, h3, h4⟩, h1⟩
  · obtain ⟨h1, -, h2, h3⟩ := h.planHead q hq
    exact ⟨⟨h2, h3, hp8 q hq⟩, h1⟩

/-- The plan's header is read only. -/
theorem plan_ro (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hq : InRange c.pl 48 q) : RoByte c q := by
  obtain ⟨ph, hsh, -⟩ := h.shared
  obtain ⟨-, hrd⟩ := c.K.shared_hdr _ _ _ _ _ hsh
  have hq : (q - c.pl).toNat < 48 := hq
  by_cases h8 : (q - c.pl).toNat < 8
  · exact .inr (.inr h8)
  · refine .inr (.inl ?_)
    have e : q = c.pl + 8#64 + BitVec.ofNat 64 ((q - c.pl).toNat - 8) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat,
        show 8 + ((q - c.pl).toNat - 8) = (q - c.pl).toNat by omega, addr_of_sub']
    rw [e]
    exact hrd _ (by omega)

/-- `TOPOLOGY`'s bytes that the call reads. -/
theorem topo_notW (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hq : InRange (addrOf topologyLabel) 20 q) : NotW c q ∧ ¬ c.σ0.own q := by
  have hr : c.E.reads c.m0 q := by
    have := c.E.topoReads _ _ _ h.pool _ (show (q - addrOf topologyLabel).toNat < topoBytes from hq)
    rwa [addr_of_sub'] at this
  obtain ⟨h1, h2⟩ := c.E.reads_own _ _ _ _ h.pool hr
  obtain ⟨h3, h4⟩ := h.poolReads q hr
  exact ⟨⟨h2, h4, h3⟩, h1⟩

/-- A GOT slot of the runtime's. -/
theorem got_notW (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {l : Label} (hl : l ∈ runtimeSyms) (hq : InRange (gotAddr l) 8 q) : NotW c q := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i := ⟨_, hq, (addr_of_sub' _ _).symm⟩
  exact ⟨((h.rt.2.2.2.2.1).1 l hl).1.1 i hi, h.rt.2.2.2.2.2 l hl i hi, h.wGot l hl i hi⟩

/-- A constant pool of the call's. -/
theorem runRo_mem {t : Label × List UInt8} (ht : t ∈ runRoData) (hq : InRange (addrOf t.1) t.2.length q) : RoByte c q :=
  .inl ⟨_, mem_runRo (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) ht), hq⟩

/-- The base regions that the call does not write: the plan, the GOT's slots, two constant pools, `TOPOLOGY`. -/
@[expose] def roRegions [Kraken.Labels] (c : Ctx) : List Region :=
  [(c.pl, 48), (gotAddr "malloc", 8), (gotAddr "free", 8), (gotAddr "calloc", 8), (gotAddr "bcmp", 8), (addrOf Serial.lcpi0, 16),
      (addrOf Serial.lcpi1, 16), (addrOf topologyLabel, 20)]

theorem roRegions_notW (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hp8 : ∀ q, InRange c.pl 8 q → ¬ WalkMem.WalkW c.m0 c.bl0 q) (hplan : NoWrap c.pl 48) (htopo : NoWrap (addrOf topologyLabel) 20) :
    ∀ b ∈ roRegions c, NoWrap b.1 b.2 ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → NotW c q := fun b hb ↦ by
  have got : ∀ {l : Label}, l ∈ runtimeSyms → NoWrap (gotAddr l) 8 ∧ 0 < 8 ∧ ∀ q, InRange (gotAddr l) 8 q → NotW c q := fun hl ↦
    ⟨((h.rt.2.2.2.2.1).1 _ hl).2.1, by decide, fun _ hq ↦ got_notW h hl hq⟩
  have lc : ∀ {t : Label × List UInt8}, t ∈ runRoData → t.2.length = 16 → NoWrap (addrOf t.1) 16 ∧ 0 < 16 ∧ ∀ q, InRange (addrOf t.1) 16 q → NotW c q :=
    fun {t} ht e ↦ ⟨e ▸ (h.runRo.1 t ht).2.2.1, by decide, fun q hq ↦ (ro_notW h hp8 (runRo_mem ht (e ▸ hq))).1⟩
  simp only [roRegions, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hplan, Nat.succ_pos _, fun q hq ↦ (ro_notW h hp8 (plan_ro h hq)).1⟩
  · exact got (by decide)
  · exact got (by decide)
  · exact got (by decide)
  · exact got (by decide)
  · exact lc (t := (".LCPI485_0", _)) List.mem_cons_self rfl
  · exact lc (t := (".LCPI485_1", _)) (.tail _ List.mem_cons_self) rfl
  · exact ⟨htopo, Nat.succ_pos _, fun q hq ↦ (topo_notW h hq).1⟩

/-- An object's length tells its place in the base regions. -/
@[expose] def objLen (i : Nat) : Nat := if i = 1 then 104 else if i = 3 then 768 else if i = 4 then 288 else 24

/-- **Each base region** is the frame, an object, or one that the call does not write. -/
theorem baseRegions_cases {j : Nat} {b : Region} (hb : (baseRegions c)[j]? = some b) : (j = 0 ∧ b = (c.R - 8#64, 2456)) ∨
    (b ∈ objRegions c ∧ b.2 = objLen j ∧ (j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5)) ∨ (j ∉ wIdx ∧ b ∈ roRegions c) := by
  have hj : j < 13 := (List.getElem?_eq_some_iff.1 hb).1
  interval_cases j <;> cases hb
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨.head _, rfl, .inl rfl⟩)
  · exact .inr (.inr ⟨by decide, List.mem_cons_self⟩)
  · exact .inr (.inl ⟨.tail _ (.head _), rfl, .inr (.inl rfl)⟩)
  · exact .inr (.inl ⟨.tail _ (.tail _ (.head _)), rfl, .inr (.inr (.inl rfl))⟩)
  · exact .inr (.inl ⟨.tail _ (.tail _ (.tail _ (.head _))), rfl, .inr (.inr (.inr rfl))⟩)
  all_goals exact .inr (.inr ⟨by decide, by simp only [roRegions, List.mem_cons, true_or, or_true]⟩)

omit [Host] in
theorem arith_stk {r S F : Nat} (h1 : S + F ≤ r) (h2 : r + 8 ≤ 2 ^ 64) : r - (S + F) + (S + F + 8) ≤ 2 ^ 64 := by omega

omit [Host] in
theorem arith_frm {r S F q : Nat} (h1 : S + F ≤ r) (hF : 2448 ≤ F) (h : r - 2448 ≤ q ∧ q < r - 2448 + 2456) :
    r - (S + F) ≤ q ∧ q < r - (S + F) + (S + F + 8) := by omega

/-- The `Run` holds no byte that the call only reads. -/
theorem run_notRo (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hp8 : ∀ q, InRange c.pl 8 q → ¬ WalkMem.WalkW c.m0 c.bl0 q) {p : BitVec 64} (hp : InRange c.ra runBytes p) :
    ¬ RoByte c p := fun hr ↦ (ro_notW h hp8 hr).1.2.2 ⟨(c.ra, runBytes), List.mem_append_left _ (.tail _ (.tail _ (.head _))), hp⟩

/-- Nor one of the hints' constants. -/
theorem run_notConst {p : BitVec 64} (n : ¬ RoByte c p) : ¬ ConstByte p := by
  have cr : ∀ {r : Region}, r ∈ (WalkMem.constRegs : List Region) → ¬ InRange r.1 r.2 p := fun hr hin ↦ n (.inl ⟨_, mem_constRegs hr, hin⟩)
  rintro (⟨l, hl, hin⟩ | hin | hin)
  · exact cr (r := (addrOf l, 16)) (List.mem_append_left _ (List.mem_map_of_mem hl)) hin
  · exact cr (List.mem_append_right _ (.head _)) hin
  · exact cr (List.mem_append_right _ (.tail _ (.tail _ (.head _)))) hin

/-- Nor the vtable's word. -/
theorem run_notVtable {p : BitVec 64} (n : ¬ RoByte c p) : ¬ InRange (addrOf vtableLabel + 32#64) 8 p := fun hin ↦
  n (.inl ⟨_, mem_constRegs (List.mem_append_right _ (.tail _ (.head _))), hin⟩)

/-- Nor `Prediction::args`' data. -/
theorem run_notArgs {p : BitVec 64} (n : ¬ RoByte c p) : ¬ ArgsFoot p := by
  rintro (hin | ⟨t, ht, hin⟩)
  · exact n (.inl ⟨_, mem_segRo (List.mem_append_left _ (.tail _ (.head _))), hin⟩)
  · have e : t.2.length = 16 := by
      simp only [SegRun.Args.argsConsts, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact n (.inl ⟨(addrOf t.1, 16), mem_segRo (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun q : Label × List UInt8 ↦ (addrOf q.1, 16)) ht))), e ▸ hin⟩)

/-- **The `Run` holds no byte that the callees' environment reads.** -/
theorem run_off (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hp8 : ∀ q, InRange c.pl 8 q → ¬ WalkMem.WalkW c.m0 c.bl0 q)
    (hkit : KitImage c) : ∀ p, InRange c.ra runBytes p → RunOff c p := fun p hp ↦
  have n := run_notRo h hp8 hp
  ⟨fun hr ↦ n (.inr (.inl hr)), fun _ hr hin ↦ n (.inl ⟨_, mem_roData hr, hin⟩), run_notConst n, run_notVtable n, fun ⟨_, hr, hin⟩ ↦
    n (.inl ⟨_, mem_errConst hr, hin⟩), fun _ ht hin ↦ n (runRo_mem ht hin), fun hin ↦ run_notArgs n (.inl hin), fun t ht hin ↦
    run_notArgs n (.inr ⟨t, ht, hin⟩), fun hr ↦ n (hkit p (.inl hr)), fun hr ↦ n (hkit p (.inr hr))⟩

end LayoutPre

open LayoutPre

/-- **`Layout` at the entry.** `hp8`: the call does not write the plan's first word; `hplan`: the plan's header does not wrap; `htopo`: nor does `TOPOLOGY` (the link, `PoolHome.nw`); `hkit`: the segment
workers' shared reads are the call's (`KitImage.of_reads`); `hal`: the constant pools' alignment (`RunEnv.runRo`). -/
theorem Layout.of_pre (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hp8 : ∀ q, InRange c.pl 8 q → ¬ WalkMem.WalkW c.m0 c.bl0 q) (hplan : NoWrap c.pl 48) (htopo : NoWrap (addrOf topologyLabel) 20) (hkit : KitImage c)
    (hal : (addrOf Serial.lcpi0).toNat % 16 = 0 ∧ (addrOf Serial.lcpi1).toNat % 16 = 0) : Layout c := by
  obtain ⟨hob, hpw⟩ := h.disj
  have hob : ∀ r ∈ objRegions c, NoWrap r.1 r.2 := fun r hr ↦ hob r (List.mem_append_left _ hr)
  have hpw : (objRegions c).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := (List.pairwise_append.1 hpw).1
  have objW : ∀ {r : Region}, r ∈ objRegions c → ∀ {q}, InRange r.1 r.2 q → WalkMem.WalkW c.m0 c.bl0 q := fun hr _ hq ↦
    ⟨_, List.mem_append_left _ hr, hq⟩
  -- the frame, on the call's stack
  have hf := segRunFrame_eq
  have s1 : c.S + segRunFrame ≤ (rspOf c.m0).toNat := h.rt.1.1
  have s2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h.rt.1.2.1
  have e8 : c.R - 8#64 = rspOf c.m0 - BitVec.ofNat 64 2448 := by
    unfold Ctx.R
    rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl, BitVec.sub_sub]
  have eR : (c.R - 8#64).toNat = (rspOf c.m0).toNat - 2448 := by rw [e8]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have eS : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat = (rspOf c.m0).toNat - (c.S + segRunFrame) := KeccakGkr.toNat_sub_of_le s1
  have frW : NoWrap (c.R - 8#64) 2456 := by unfold NoWrap; omega
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by unfold NoWrap; rw [eS]; exact arith_stk s1 s2
  have frS : ∀ {q}, InRange (c.R - 8#64) 2456 q → scratchRet c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff frW, eR] at hq
    refine (ProverX64V3Clmul.Runtime.inRange_iff hnw).2 ?_
    rw [eS]
    exact arith_frm s1 (by rw [hf]; exact Nat.le_add_right _ _) hq
  have ro := roRegions_notW h hp8 hplan htopo
  have opos : ∀ r ∈ objRegions c, 0 < r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by decide : 0 < walkResBytes)
    · exact (by decide : 0 < WalkMem.memBytes)
    · exact (by decide : 0 < runBytes)
    · exact (by decide : 0 < 24)
  have pair : ∀ {a b : Region}, 0 < a.2 → 0 < b.2 → (∀ q, InRange a.1 a.2 q → InRange b.1 b.2 q → False) → Apart a.1 a.2 b.1 b.2 := fun h1 h2 h3 ↦
    apart_of_inRange h1 h2 h3
  have fobj : ∀ {b : Region}, b ∈ objRegions c → Apart (c.R - 8#64) 2456 b.1 b.2 := fun hb ↦
    pair (a := (c.R - 8#64, 2456)) (Nat.succ_pos _) (opos _ hb) fun q h1 h2 ↦ (h.wOk q (objW hb h2)).2.1 (frS h1)
  have base : ∀ b ∈ baseRegions c, NoWrap b.1 b.2 ∧ Mapped c.m0.dmem b.1 b.2 := fun b hb ↦ by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
    rcases baseRegions_cases hj with ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact ⟨frW, fun i hi ↦ BarFix.mapped h.rt.1.2.2 (frS (inRange_ofLt hi))⟩
    · refine ⟨hob b h1, ?_⟩
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact h.res
      · exact h.objsMapped.1
      · exact h.objsMapped.2.1
      · exact h.objsMapped.2.2
    · exact ⟨(ro b h1).1, fun i hi ↦ ((ro b h1).2.2 _ (inRange_ofLt hi)).1⟩
  exact
    { noWrap := fun r hr ↦ (base r hr).1
      mapped := fun r hr ↦ (base r hr).2
      apart := fun i j a b hi hij ha hb ↦ by
        rcases baseRegions_cases ha with ⟨i0, rfl⟩ | ⟨a1, a2, a3⟩ | ⟨a1, -⟩
        · rcases baseRegions_cases hb with ⟨j0, -⟩ | ⟨b1, -⟩ | ⟨-, b1⟩
          · exact absurd (i0.trans j0.symm) hij
          · exact fobj b1
          · exact pair (a := (c.R - 8#64, 2456)) (Nat.succ_pos _) (ro b b1).2.1 fun q h1 h2 ↦ ((ro b b1).2.2 q h2).2.1 (frS h1)
        · rcases baseRegions_cases hb with ⟨-, rfl⟩ | ⟨b1, b2, b3⟩ | ⟨-, b1⟩
          · exact Or.symm (fobj a1)
          · refine Merge.pairwise_apart hpw a1 b1 fun e ↦ hij ?_
            have e : objLen i = objLen j := a2.symm.trans ((congrArg Prod.snd e).trans b2)
            rcases a3 with rfl | rfl | rfl | rfl <;> rcases b3 with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd e (by decide)
          · exact pair (opos a a1) (ro b b1).2.1 fun q h1 h2 ↦ ((ro b b1).2.2 q h2).2.2 (objW a1 h1)
        · exact absurd hi a1
      align := h.align
      lcpi := hal
      runRo0 := fun t ht i hi ↦ by
        have e : t.2.length = 16 := by
          simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> rfl
        obtain ⟨⟨h1, -, h2⟩, h3⟩ := ro_notW h hp8 (runRo_mem ht (e.symm ▸ inRange_ofLt hi))
        exact ⟨h3, fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, List.mem_append_right _ hb, hin⟩, h1⟩
      entry0 := fun p ⟨r, hr, hp⟩ ↦ by
        have key : NotW c p ∧ ¬ c.σ0.own p := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ro_notW h hp8 (plan_ro h hp)
          · exact topo_notW h hp
        exact ⟨key.2, fun ⟨b, hb, hin⟩ ↦ key.1.2.2 ⟨b, List.mem_append_right _ hb, hin⟩, key.1.1⟩
      planHeadOff := fun i hi ↦ (h.planHead _ (inRange_ofLt hi)).2.2.2
      runOff := run_off h hp8 hkit
      hole := h.hole }

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Layout.of_pre
