module

public import ProverAsm.Whir.X64.PcsOpen.OpenCallees
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Contract.Layout.ArgsUnique

/-!
# `pcs::open`: the opening is called with its whole precondition

`open_pre`: the state at the opening's call (`OpenStart`) has all of `OpenPre` for the arguments `openArgs`.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}
  {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)} {p : BitVec 64}

/-- All claims of the opening, in their order. -/
theorem OpenStart.points (H : OpenStart rt S σ0 a m0 g c ps p d) : (ps ++ [(p, oodPoint a)]).map (·.2) = a.all.map (pointOf a.μ) := by
  have h := H.copied.done
  rw [H.all, ← given_length, List.take_length] at h
  rw [List.map_append, h, PcsOpenArgs.all, List.map_append]
  rfl

theorem OpenStart.ptsOk (H : OpenStart rt S σ0 a m0 g c ps p d) (hz : 0 < a.z.length) : PtsOk (ps ++ [(p, oodPoint a)]) := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact H.copied.ptrs x hx
  · rw [List.mem_singleton.mp hx]
    exact ⟨H.point.1, H.point.2, fun h => absurd h (Nat.ne_of_gt hz)⟩

/-- A point of a claim has at most `μ` coordinates. -/
theorem point_length (hsl : ∀ x ∈ a.rest, Sliced a.μ x) (hz : a.z.length = a.μ) (hμ : a.μ ≤ 30) (H : OpenStart rt S σ0 a m0 g c ps p d) : ∀ x ∈ ps ++ [(p, oodPoint a)], x.2.lowPoint.length ≤ a.μ ∧ x.2.offset < 2 ^ 64 := by
  intro x hx
  have h := H.points
  have hm : x.2 ∈ a.all.map (pointOf a.μ) := h ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
  rw [← e]
  rcases List.mem_append.mp hy with hy | hy
  · have := hsl y hy
    cases y with
    | ring => exact this.elim
    | ood z v => exact ⟨Nat.le_of_eq this, show 0 < 2 ^ 64 by decide⟩
    | column l cl =>
      refine ⟨by show cl.point.length ≤ a.μ; rw [this.1]; exact this.2.1, ?_⟩
      show blockOff a.μ (l.placement cl.column).variableCount (l.placement cl.column).index < 2 ^ 64
      have hv := this.2.1
      have h1 : blockOff a.μ (l.placement cl.column).variableCount (l.placement cl.column).index < 2 ^ (a.μ - (l.placement cl.column).variableCount) * 2 ^ (l.placement cl.column).variableCount :=
        Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      rw [← Nat.pow_add, Nat.sub_add_cancel hv] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [List.mem_singleton.mp hy]; exact ⟨Nat.le_of_eq hz, show 0 < 2 ^ 64 by decide⟩

omit [Host] in
theorem slice_small : ∀ s ∈ queriesSlices, ∀ w ∈ s.2, w < 2 ^ 64 := by decide +kernel

omit [Host] in
theorem shape_small {μ ρ : Nat} (h : Whir.Admissible μ ρ) : ∀ x ∈ Whir.ladderShape μ ρ, x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 := by
  obtain ⟨i, j, rfl, rfl⟩ := admissible_iff.mp h
  exact (by decide +kernel : ∀ i : Fin 15, ∀ j : Fin 4, ∀ x ∈ Whir.ladderShape (16 + i.val) (1 + j.val), x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) i j

/-- The blocks that the call takes are those that the caller of `pcs::open` gives: their headers have not changed. -/
theorem open_taken (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0)
    (h : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] new txt σ d) : (openArgs a m0 g (ps ++ [(p, oodPoint a)])).taken d.dmem = a.taken m0.dmem := by
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  have mem : ∀ r ∈ [(a.ps, proverStateBytes), (a.committed, proverDataBytes), (a.stackVec, 24), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)], r ∈ oldRs a :=
    fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)
  have wd : ∀ {r : BitVec 64 × Nat} {o : Nat}, r ∈ oldRs a → o + 8 ≤ r.2 → wordOf d.dmem (off r.1 o) 8 = wordOf m0.dmem (off r.1 o) 8 := fun {r o} hr ho => wordOf_congr fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact C.same (old_still h0.pre hr (by omega))
  have wd0 : ∀ {r : BitVec 64 × Nat}, r ∈ oldRs a → 8 ≤ r.2 → wordOf d.dmem r.1 8 = wordOf m0.dmem r.1 8 := fun {r} hr ho => wordOf_congr fun i hi => C.same (old_still h0.pre hr (by omega))
  have mcom : (a.committed, proverDataBytes) ∈ oldRs a := mem _ (by simp)
  have msv : (a.stackVec, 24) ∈ oldRs a := mem _ (by simp)
  unfold PcsOpenArgs.taken OpenArgs.taken openArgs
  simp only
  rw [wd0 msv (show 8 ≤ 24 by decide), wd (o := 72) mcom (show 72 + 8 ≤ 168 by decide), wd (o := 96) mcom (show 96 + 8 ≤ 168 by decide), wd (o := 120) mcom (show 120 + 8 ≤ 168 by decide), wd0 mcom (show 8 ≤ 168 by decide), wd (o := 56) mcom (show 56 + 8 ≤ 168 by decide), wd (o := 48) mcom (show 48 + 8 ≤ 168 by decide)]

/-- **The opening's arguments in memory**: the caller's `ProverState`, stack, `ProverData` and ring claim, as at the entry of `pcs::open`. -/
theorem open_kept_args (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0)
    (h : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] new txt σ d) :
    ProverStateAt d.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧ VecKAt d.dmem a.stackVec a.stackBuf a.stack ∧ ProverDataAt d.dmem a.committed a.dataBufs a.μ a.ρ a.stack ∧
      RingOpenAt d.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices := by
  have hE := entryOf h0.pre
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, q14, -, -, -, -, -, q20, -, -, -, -, -, -, -, -, q29, -, -, -, -, -, -, -, q37, -, -, -, -⟩ := id h0.pre
  have keep : Keeps (oldRs a) m0.dmem d.dmem := fun r hr i hi _ => C.same (old_still h0.pre hr hi)
  have mem : ∀ r ∈ [(a.ps, proverStateBytes), (a.committed, proverDataBytes), (a.stackVec, 24), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)], r ∈ oldRs a :=
    fun r hr => List.mem_append_left _ (List.mem_append_left _ hr)
  have own : ∀ b ∈ a.owned, b ∈ oldRs a := fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)
  have mcom : (a.committed, proverDataBytes) ∈ oldRs a := mem _ (by simp)
  have msv : (a.stackVec, 24) ∈ oldRs a := mem _ (by simp)
  have tk : ∀ b ∈ ([(a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8), (a.dataBufs.ev, 8 * wordOf m0.dmem (off a.committed 72) 8), (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.committed 96) 8), (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.committed 120) 8)] ++
      (if wordOf m0.dmem a.committed 8 = 2 then [] else [(BitVec.ofNat 64 (wordOf m0.dmem (off a.committed 56) 8), 8 * wordOf m0.dmem (off a.committed 48) 8)])), 0 < b.2 → b ∈ oldRs a := fun b hb h0 => own b (q37 b (List.mem_filter.mpr ⟨hb, by simpa using h0⟩))
  have kps : ProverStateAt d.dmem a.ps a.sponge a.proof a.openings a.psBufs := keep.proverState q14 (mem _ (by simp)) fun r hr => List.mem_append_right _ hr
  have kst : VecKAt d.dmem a.stackVec a.stackBuf a.stack := ⟨keep.vec q20.1 (Sub.self msv le_rfl), keep.ks q20.2 (Keeps.sub_cap q20.1 fun h0 => tk _ (by simp) h0)⟩
  have kdt : ProverDataAt d.dmem a.committed a.dataBufs a.μ a.ρ a.stack := keep.proverData hE.com.2.1 (Sub.self mcom le_rfl) (fun h0 => tk _ (by simp) h0) (fun h0 => tk _ (by simp) h0) (fun h0 => tk _ (by simp) h0) (fun hne h0 => tk _ (by rw [ite_eq_right hne]; simp) h0)
  have krg : RingOpenAt d.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices := keep.ringOpen q29 (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
  exact ⟨kps, kst, kdt, krg⟩

/-- **The configuration** that the call gets, in its memory. -/
theorem open_config (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (hlow : Low m0.dmem) (H : OpenStart rt S σ0 a m0 g c ps p d)
    (h : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(p, oodPoint a)])) (copyText a g (ps ++ [(p, oodPoint a)])) σ d) :
    WhirConfigAt d.dmem (arg m0 104) ⟨g 40, g 41, a.queryArray.1⟩ (openLevels a) := by
  have hE := entryOf h0.pre
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  obtain ⟨-, -, -, -, q5, -, -, -, q9, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id h0.pre
  have hL := H.copied.lad.size
  have hsl : (Whir.ladderShape a.μ a.ρ).length = (slotOf a).2.length := slot_length hE.adm
  have live : ∀ x ∈ copyBlocks a g c (ps ++ [(p, oodPoint a)]), x.1 ≠ 0 := fun x hx => (h.rtAt.2.1.2.2 x (h.mem_live hx)).2.2.1
  have n40 : g 40 ≠ 0 := live (g 40, 8 * c) (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have n41 : g 41 ≠ 0 := live (g 41, 8 * c) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hlv := zip_maps hsl
  have bytes : ∀ t ∈ copyText a g (ps ++ [(p, oodPoint a)]), BytesAt d.dmem t.1 t.2 := fun t ht => (h.txt t ht).2
  have hqb := query_reg h0.pre
  have hnm : ∀ (x : BitVec 64) (w : Nat) {o n : Nat}, (o = 104 ∨ o = 128) → UsizeAt d.dmem (arg m0 o) c ∧ UsizeAt d.dmem (arg m0 (o + 8)) x.toNat ∧ UsizeAt d.dmem (arg m0 (o + 16)) n → n ≤ c → x ≠ 0 → x.toNat % 8 = 0 → VecAt d.dmem (arg m0 o) x n := fun x w {o n} _ hu hnc hx hx8 =>
    ⟨c, hu.1, by rw [show off (arg m0 o) 8 = arg m0 (o + 8) by rw [arg, arg, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]; exact hu.2.1, by rw [show off (arg m0 o) 16 = arg m0 (o + 16) by rw [arg, arg, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]; exact hu.2.2, hnc, by omega, hx, hx8⟩
  have usz : ∀ {x : BitVec 64} {ws : List Nat}, NoWrap x (8 * ws.length) → (∀ w ∈ ws, w < 2 ^ 64) → BytesAt d.dmem x (wordsLE ws) → UsizesAt d.dmem x ws := fun hw hs hb => ⟨hw, fun i hi => us_of_bytes hs hb i hi⟩
  have l1 : (openLevels a).map (·.fold) = (Whir.ladderShape a.μ a.ρ).map (·.1) := hlv.1
  have l2 : (openLevels a).map (·.logInvRate) = (Whir.ladderShape a.μ a.ρ).map (·.2) := hlv.2.1
  have l3 : (openLevels a).map (·.queries) = (slotOf a).2 := hlv.2.2
  have small : ∀ x ∈ Whir.ladderShape a.μ a.ρ, x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 := shape_small hE.adm
  have lad : ∀ t ∈ ladText a g, BytesAt d.dmem t.1 t.2 := fun t ht => bytes t (List.mem_append_right _ (List.mem_append_right _ ht))
  have nw : ∀ x ∈ ladBlocks g c, NoWrap x.1 x.2 := fun x hx => (h.rtAt.2.1.2.2 x (h.mem_live (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))).2.1
  have nw1 := nw (g 40, 8 * c) List.mem_cons_self
  have nw2 := nw (g 41, 8 * c) (List.mem_cons_of_mem _ List.mem_cons_self)
  unfold NoWrap at nw1 nw2
  simp only at nw1 nw2
  have add : ∀ o, off (arg m0 104) o = arg m0 (104 + o) := fun o => by rw [arg, arg, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ht := (q5.2.2.1 _ (List.mem_append_left _ (List.mem_append_right _ (query_table hE.adm)))).1.1
  have hqw : ∀ w ∈ (slotOf a).2, w < 2 ^ 64 := slice_small _ (slot_slices _ (slotIdx_lt hE.adm))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, q9.1, ?_⟩
  · show VecAt d.dmem (arg m0 104) (g 40) ((openLevels a).map (·.logInvRate)).length
    rw [l2, List.length_map]
    exact hnm _ 0 (.inl rfl) H.rates hL.2.2 n40 H.copied.lad.al.1
  · show UsizesAt d.dmem (g 40) ((openLevels a).map (·.logInvRate))
    rw [l2]
    exact usz (by unfold NoWrap; rw [List.length_map]; omega) (fun w hw => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw; exact (small x hx).2) (lad _ List.mem_cons_self)
  · show VecAt d.dmem (off (arg m0 104) 24) (g 41) ((openLevels a).map (·.fold)).length
    rw [l1, List.length_map, add]
    exact hnm _ 0 (.inr rfl) H.folds hL.2.2 n41 H.copied.lad.al.2
  · show UsizesAt d.dmem (g 41) ((openLevels a).map (·.fold))
    rw [l1]
    exact usz (by unfold NoWrap; rw [List.length_map]; omega) (fun w hw => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw; exact (small x hx).1) (lad _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · show UsizeAt d.dmem (off (arg m0 104) 48) (addrOf (slotOf a).1).toNat
    rw [add]; exact H.queries.1
  · show UsizeAt d.dmem (off (arg m0 104) 56) (openLevels a).length
    rw [add, levels_length hsl, hsl]; exact H.queries.2
  · intro h0'
    have h8 := q9.1
    have hz8 : ¬ a.queryArray.1.toNat < 8 := fun h => by
      have h1 := hqb.mapped 0 hqb.pos
      rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp (hlow _ h)] at h1; cases h1
    exact hz8 (by rw [show a.queryArray.1 = 0 from h0']; decide)
  · show UsizesAt d.dmem a.queryArray.1 ((openLevels a).map (·.queries))
    rw [l3]
    exact usz hqb.stack.1 hqw (hqb.bytes C (Nat.le_of_eq (ProverAsm.Bus.X64.Balance.length_wordsLE _)) ht)

/-- **The claims** that the call gets, in its memory: the caller's, and the out-of-domain claim last. -/
theorem open_claims (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (H : OpenStart rt S σ0 a m0 g c ps p d)
    (h : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(p, oodPoint a)])) (copyText a g (ps ++ [(p, oodPoint a)])) σ d) :
    StackClaimsAt d.dmem (g 45) ((ps ++ [(p, oodPoint a)]).map (·.1)) (a.all.map (pointOf a.μ)) := by
  have hE := entryOf h0.pre
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, q18, -, -, -, -, -, -, -, -, q27, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id h0.pre
  have hz : 0 < a.z.length := (ood_src hE q18).1
  have hok := H.ptsOk hz
  have hμ : a.μ ≤ 30 := by have := hE.adm; unfold Whir.Admissible Whir.maxLogStack at this; omega
  have hps63 := point_length q27 q18 hμ H
  have bytes : ∀ t ∈ copyText a g (ps ++ [(p, oodPoint a)]), BytesAt d.dmem t.1 t.2 := fun t ht => (h.txt t ht).2
  show StackClaimsAt d.dmem (g 45) ((ps ++ [(p, oodPoint a)]).map (·.1)) (a.all.map (pointOf a.μ))
  rw [← H.points]
  have nw : ∀ x ∈ copyBlocks a g c (ps ++ [(p, oodPoint a)]), NoWrap x.1 x.2 := fun x hx => (h.rtAt.2.1.2.2 x (h.mem_live hx)).2.1
  refine claims_at (by rw [List.length_append, H.all]; exact nw _ List.mem_cons_self) hok (fun x hx w hw => ?_) (fun x hx => ⟨by have := (hps63 x hx).1; omega, ?_⟩) (fun t ht => bytes t (List.mem_append_left _ ht)) fun t ht => bytes t (List.mem_append_right _ (List.mem_append_left _ ht))
  · have h1 := (hps63 x hx).1
    have h2 := (hps63 x hx).2
    simp only [claimWords, ProverAsm.Statement.limbWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact BitVec.isLt _
    · omega
    · exact h2
    all_goals exact UInt64.toNat_lt _
  · by_cases h0' : 0 < x.2.lowPoint.length
    · exact nw (x.1, 24 * x.2.lowPoint.length) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using h0'⟩, rfl⟩)))
    · unfold NoWrap; have := x.1.isLt; omega

/-- **The opening's precondition.** -/
theorem open_pre (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (hlow : Low m0.dmem) (hpt : 0 < a.point.length) (hn : a.rest.length + 1 < 512) (hS : 352 ≤ S) (H : OpenStart rt S σ0 a m0 g c ps p d) :
    ∃ σ, Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(p, oodPoint a)])) (copyText a g (ps ++ [(p, oodPoint a)])) σ d ∧ OpenPre rt (S - 352) σ T pool wp tb cell sc (openArgs a m0 g (ps ++ [(p, oodPoint a)])) d := by
  have hE := entryOf h0.pre
  have hst := stk hE
  have e1 := rsp_sub hE hS
  obtain ⟨⟨σ, h⟩, hdf, hpw⟩ := H.heap
  refine ⟨σ, h, ?_⟩
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41⟩ := id h0.pre
  have hz : 0 < a.z.length := (ood_src hE q18).1
  have hL := H.copied.lad.size
  have hsl : (Whir.ladderShape a.μ a.ρ).length = (slotOf a).2.length := slot_length hE.adm
  have hL0 : 0 < (Whir.ladderShape a.μ a.ρ).length := by
    have := (query_reg h0.pre).pos
    have e : a.queryArray.2 = 8 * (slotOf a).2.length := rfl
    omega
  have hok := H.ptsOk hz
  have hnew := news_ok (g := g) (c := c) hok ⟨hL0, hL.2.2⟩
  have live : ∀ x ∈ copyBlocks a g c (ps ++ [(p, oodPoint a)]), x.1 ≠ 0 := fun x hx => (h.rtAt.2.1.2.2 x (h.mem_live hx)).2.2.1
  have n40 : g 40 ≠ 0 := live (g 40, 8 * c) (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have n41 : g 41 ≠ 0 := live (g 41, 8 * c) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have n45 : g 45 ≠ 0 := live (g 45, 56 * (a.rest.length + 1)) List.mem_cons_self
  have hnpw := news_pairwise (g := g) (c := c) hok hL.2.2 ⟨ge8 n45 H.copied.al, ge8 n40 H.copied.lad.al.1, ge8 n41 H.copied.lad.al.2⟩ hpw
  have hp := open_perm (m0 := m0) (g := g) H.points hsl
  have htk := open_taken (g := g) (ps := ps) (p := p) h0 h
  have stay : ∀ b ∈ σ0.live, b ≠ a.oodBlock m0.dmem → b ∈ σ.live := fun b hb hne => (h.live b).mpr (.inl ⟨hb, fun hb' => hne (List.mem_singleton.mp hb')⟩)
  have stay' : ∀ b ∈ callerRs a, b ∈ σ0.live → b ∈ σ.live := fun b hb hl => stay b hl fun e => by
    have h1 := caller_apart h0.pre hb
    have h2 := (q1.2.2.1.2.2 b hl).2.2.2.2.1
    rw [← e] at h1
    unfold Apart at h1; omega
  have hμ : a.μ ≤ 30 := by have := hE.adm; unfold Whir.Admissible Whir.maxLogStack at this; omega
  have hro := fun t (ht : t ∈ openRo) => openRo_reg h0 t ht
  have hqb := query_reg h0.pre
  have e3 : (rspOf m0 - BitVec.ofNat 64 352 - BitVec.ofNat 64 (S - 352)).toNat = (rspOf m0).toNat - S := by rw [sub_nat (by rw [e1]; omega), e1]; omega
  have arg_eq : ∀ k, off (rspOf d) (8 * k) = arg m0 (8 * k) := fun k => by rw [H.rsp]; rfl
  have sarg : ∀ {k n}, UsizeAt d.dmem (arg m0 (8 * k)) n → stackArg d k = n := fun {k n} hu => by
    unfold stackArg; rw [arg_eq]; exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).2
  have mro : ∀ {x}, x ∈ openRo → RoReg S σ0 a m0 x := fun hx => hro _ hx
  have tls : ∀ {l : Label}, (addrOf l, 16) ∈ openRo → TlsIndexAt m0.dmem (addrOf l) → TlsIndexAt d.dmem (addrOf l) := fun {l} hm ht => ⟨(mro hm).mapped_at C, ht.2.1, (mro hm).word C (o := 8) (show 8 + 8 ≤ 16 by decide) ht.2.2⟩
  have merr : (gotAddr "__errno_location", 8) ∈ openRo := by unfold openRo; simp
  have mcl : claimOnceSlot ∈ openRo := by unfold openRo; simp
  obtain ⟨kps, kst, kdt, krg⟩ := open_kept_args h0 h
  refine ⟨?_, (C.dispatch).2.2.1, ?_, hdf, C.callees hlow hS H.rsp hnew hp, vt_word C (fun v hv => vt_ro v ?_) q6, H.rdi.trans q13, kps,
    by rw [H.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl, ladder_eq hE.adm, H.rdx, kst, q21, q22, q23,
    H.rcx, kdt,
    H.r8, ?_, H.r9, (sarg (k := 1) H.count).trans (by show _ = a.all.length; simp [PcsOpenArgs.all]), ?_, ?_, (sarg (k := 2) H.ring).trans (congrArg BitVec.toNat q28), krg,
    q30, q31, q32, q33, q34, ?_, fun b hb => stay' b (by unfold callerRs; simp [show b ∈ a.owned from hb]) (q35 b hb), fun b hb => q37 b (by rwa [htk] at hb), fun b hb => stay' b (List.mem_append_right _ hb) (q38 b hb),
    ⟨C.regions hlow hpt hS H.rsp hqb q9.2.1 hnew hnpw hp, fun t ht => ⟨off_open hE hS H.rsp (mro ht).stack, fun i hi => C.not_own ((mro ht).still h0.pre hi), (h0.ro.2.1 t ht).2.2⟩, fun t ht => C.ro_apart hlow hS hnew hp (mro ht) (h0.counts t ht)⟩,
    C.scratchPre hS hnew hp, C.sharedApart hS H.rsp hnew hp, C.tables hS H.rsp (fun t ht => mro (by unfold openRo; simp [ht])) h0.consts.1, fun j hj i hi => ?_, tls (by unfold openRo tlsIndexRegions; simp) h0.tls.1, tls (by unfold openRo tlsIndexRegions; simp) h0.tls.2,
    C.rodata (fun t ht i hi => (mro ht).still h0.pre hi) h0.safe.1, h0.safe.2.1, fun r hr => off_open hE hS H.rsp (h0.safe.2.2 r hr), ⟨?_, h0.once.1.2⟩, ⟨(mro merr).mapped_at C, h0.once.2.2.1, fun i hi hs => h0.once.2.2.2 i hi (scratch_open hE hS H.rsp hs)⟩, h0.links.1, h0.links.2,
    by show a.all.length + 1 ≤ 512; simp only [PcsOpenArgs.all, List.length_append, List.length_cons, List.length_nil]; omega⟩
  · -- the runtime's precondition on the stack that is left
    refine ⟨⟨by rw [H.rsp, e1]; omega, by rw [H.rsp, e1]; omega, fun i hi => ?_⟩, h.rtAt.1, h.rtAt.2.1, fun q hq ho => ((stOk hE (fun _ h => List.mem_singleton.mp h)) q (scratch_open hE hS H.rsp hq)).1 (h.own q ho), h.rtAt.2.2, fun l hl i hi hq => q1.2.2.2.2.2 l hl i hi (scratch_open hE hS H.rsp hq)⟩
    have hq : scratchRet m0 S (rspOf d - BitVec.ofNat 64 (S - 352) + BitVec.ofNat 64 i) := scratch_open hE hS H.rsp (inRange_lt hi)
    cases he : d.dmem.get? (rspOf d - BitVec.ofNat 64 (S - 352) + BitVec.ofNat 64 i) with
    | none => exact absurd (h.none (by rw [he]; rfl)) ((stOk hE (fun _ h => List.mem_singleton.mp h)) _ hq).1
    | some _ => rfl
  · rw [H.rsp, e1]; omega
  · simp only [List.mem_append]; exact .inl (.inl (.inl (.inl hv)))
  · exact open_config h0 hlow H h
  · exact open_claims h0 H h
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact q27 x hx
    · rw [List.mem_singleton.mp hx]; exact q18
  · rw [H.rsp]
    exact mapped_append (n := 8) (m := 8) (word_mapped H.count) (by rw [show off (off (rspOf m0 - BitVec.ofNat 64 352) 8) 8 = arg m0 16 by rw [arg, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]]; exact word_mapped H.ring)
  · obtain ⟨v, hv, hv'⟩ := h0.consts.2 j hj i hi
    have hm : (addrOf j.1, 4 * j.2.length) ∈ openRo := by
      unfold openRo jumpRegions
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨j, hj, rfl⟩)))))
    exact ⟨v, (mro hm).word C (show 4 * i + 4 ≤ 4 * j.2.length by omega) hv, hv'⟩
  · have hw := (mro mcl).word C (o := 0) (n := 8) (show 0 + 8 ≤ 8 by decide) (v := (Kraken.label! claimOnceClosureLabel).toBitVec.toNat) (by rw [BitVec.add_zero]; exact h0.once.1.1)
    rwa [BitVec.add_zero] at hw

end
end

#guard_axioms open_pre

end ProverAsm.Whir.X64.PcsOpen
