module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsLayout
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Ctx
import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts
import ProverAsm.Commit.X64.Ood.Point

/-!
# `Witness::prove`'s `BitFold` dispatch: the job's memory at the head (x86-64)

- `layF`: the job's layout (`OpenFolds.Lay`) in `prove`'s frame and blocks; its rows are the model's (`layF_row`);
- `FoldsRd`: where a byte that the claims read lies: the frame from `104`, the scans' blocks, the bytes that `prove` only reads;
- `foldsLay`: at the head (`c746`) the job's memory is as the claims take it (`Lay.In`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **The `BitFold`s' job's layout**: its words in the frame, the groups' block (ghost `101`) and their slots' pointers, the two tables' weights, the
output's buffer (`108`). -/
def layF [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (sps : List (BitVec 64)) : OpenFolds.Lay 2 where
  e := c.base + BitVec.ofNat 64 344
  clo := c.base + BitVec.ofNat 64 256
  bp := c.base + BitVec.ofNat 64 184
  f := c.base + BitVec.ofNat 64 192
  gv := c.base + BitVec.ofNat 64 104
  gp := g 101
  wa := c.base + BitVec.ofNat 64 1048
  wp := fun k ↦ if k = 0 then g 61 else g 54
  buf := g 108
  gs := groupsM c
  sps := sps
  wt := fun k ↦ (wtsM c).getD k #[]

/-- **Where a byte that the claims read lies.** -/
def FoldsRd [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  (c.base.toNat + 104 ≤ q.toNat ∧ q.toNat < c.base.toNat + 2008) ∨ (∃ b ∈ blk702 c g, InRange b.1 b.2 q) ∨ c.Rd q

end

public section

/-- The layout's rows are the model's. -/
theorem layF_row [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {sps : List (BitVec 64)} (t : Nat) :
    (layF c g sps).row t = rowM c ((groupsM c).getD t (0, [])) := rfl

/-- A group is of one of the two tables and has `1`, `2`, `4` or `8` slots. -/
theorem group_mem {c : Call} {x : Nat × List Nat} (hx : x ∈ groupsM c) : x.1 < 2 ∧ x.2.length ∈ [1, 2, 4, 8] := by
  unfold groupsM ProverAsm.Model.KeccakGkr.stepGroups at hx
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  refine ⟨List.mem_range.mp hk, ?_⟩
  have := StepSums.splitGroups_len _ _ l hl
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using this

/-- A byte of a slice of elements. -/
theorem slice_byte {R : BitVec 64 → Prop} {d : DataMem} {p : BitVec 64} {xs : Array LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d p.toNat xs.toList) {i o : Nat} (hi : i < xs.size) (ho : o < 24) :
    d.get? (p + BitVec.ofNat 64 (24 * i + o)) = some (OpenFolds.eB (xs.getD i 0) o) ∧ R (p + BitVec.ofNat 64 (24 * i + o)) := by
  have hl : i < xs.toList.length := by rw [Array.length_toList]; exact hi
  have h1 := h.2.2.2 i hl
  rw [BitVec.ofNat_add, toNat_ofNat_eq] at h1
  have hb := ProverAsm.Commit.X64.Ood.F192At.bytes h1
  have hlen : ∀ x : LeanVM.Parameters.E, x.toBytes.length = 24 := fun x ↦ by
    simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have ho' : o < xs.toList[i].toBytes.length := by rw [hlen]; exact ho
  have e : xs.getD i 0 = xs.toList[i] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_toList]
  have hr := (f192At_byte h1 ho).2
  have hv := hb o ho'
  rw [add_add_ofNat] at hr hv
  refine ⟨hv.trans ?_, hr⟩
  rw [e]
  unfold OpenFolds.eB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho', Option.getD_some]

variable [Host] {k : Nat} {c : Call}

/-- **The job's memory at the head.** -/
theorem foldsLay (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st (rtRel (RelC c))) : ∃ sps, (layF c g sps).In (FoldsRd c g) st.data.dmem := by
  have hP := hA.p.p.p.p
  obtain ⟨sps, hsl, hgr⟩ := slotPtrs hP.groups
  obtain ⟨⟨lines, σc, hr⟩, hpos, hap⟩ := id hP.run
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  let env := c746.envAt k g st.data
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval env = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show env.base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hb0, BitVec.ofInt_natCast]
  have hw := fun {o : Nat} {v : Sym} (h : (⟨0, o, 8, v⟩ : Write) ∈ c746.words) ↦ At2.wordAt0 hA hb0 h
  have hwp := fun {o p : Nat} (h : (⟨0, o, 8, .ptr 0 p⟩ : Write) ∈ c746.words) ↦ (hptr p ▸ hw h : WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 _)
  have hwv := fun {o i : Nat} (h : (⟨0, o, 8, .var i⟩ : Write) ∈ c746.words) ↦ (hw h : WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 (g i).toNat)
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hgl : (groupsM c).length ≤ (g 100).toNat := hP.groupsLen.2
  have hgl64 : (g 102).toNat = (groupsM c).length := by
    rw [hP.groupsLen.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 100).isLt; omega)]
  -- The frame's bytes.
  have hfr : ∀ o n : Nat, 104 ≤ o → o + n ≤ 2008 → NoWrap (c.base + BitVec.ofNat 64 o) n ∧ ∀ i < n, FoldsRd c g (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      (st.data.dmem.get? (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun o n h1 h2 ↦ by
    have ho := toNat_add_ofNat c.base o (by omega)
    refine ⟨by unfold NoWrap; omega, fun i hi ↦ ?_⟩
    rw [add_add_ofNat]
    refine ⟨.inl ?_, hr.stackMapped he (he.frame_stack (by omega))⟩
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  -- The blocks' bytes.
  have hnw : ∀ b ∈ blk702 c g, NoWrap b.1 b.2 := fun b hb ↦ hr.blockNw hb
  have hblk : ∀ {q}, (∃ b ∈ blk702 c g, InRange b.1 b.2 q) → FoldsRd c g q ∧ (st.data.dmem.get? q).isSome := fun h ↦
    ⟨.inr (.inl h), by obtain ⟨b, hb, hin⟩ := h; exact (hr.block_off hb hin).2⟩
  have hslB : ∀ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, b ∈ blk702 c g := fun b hb ↦ by
    unfold blk702
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
  have hgB : ∀ b ∈ capBl (g 101) (g 100) 24, b ∈ blk702 c g := fun b hb ↦ by unfold blk702; exact List.mem_append_right _ hb
  have hcB : (g 61, 24 * (g 60).toNat) ∈ blk702 c g := by
    unfold blk702
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hgm : ∀ t < (groupsM c).length, (groupsM c).getD t (0, []) ∈ groupsM c := fun t ht ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact List.getElem_mem ht
  have hent : ∀ t < (groupsM c).length, ∀ i < 24, ∃ b ∈ blk702 c g, InRange b.1 b.2 (g 101 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i) := fun t ht i hi ↦ by
    rw [add_add_ofNat]
    obtain ⟨b, hb, hin⟩ := mem_capBl hgl (inRange_of_lt (g 101) (show 24 * t + i < 24 * (groupsM c).length by omega))
    exact ⟨b, hgB b hb, hin⟩
  have hgnw := hP.groups.1
  refine ⟨sps, ?_⟩
  exact {
    words := fun p hp ↦ by
      simp only [OpenFolds.Lay.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h0]; exact hwp (o := 344) (p := 256) (by decide)
      · rw [h0]; exact hwp (o := 256) (p := 184) (by decide)
      · show WordAt _ (c.base + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) 8 _
        rw [add_add_ofNat]; exact hwp (o := 264) (p := 192) (by decide)
      · rw [h0]; exact hwv (o := 184) (i := 108) (by decide)
      · rw [h0]; exact hwp (o := 192) (p := 104) (by decide)
      · show WordAt _ (c.base + BitVec.ofNat 64 192 + BitVec.ofNat 64 8) 8 _
        rw [add_add_ofNat]; exact hwp (o := 200) (p := 1048) (by decide)
      · show WordAt _ (c.base + BitVec.ofNat 64 104 + BitVec.ofNat 64 8) 8 _
        rw [add_add_ofNat]; exact hwv (o := 112) (i := 101) (by decide)
      · show WordAt _ (c.base + BitVec.ofNat 64 104 + BitVec.ofNat 64 16) 8 (groupsM c).length
        rw [add_add_ofNat, ← hgl64]; exact hwv (o := 120) (i := 102) (by decide)
    obj := fun r hr' ↦ by
      simp only [OpenFolds.Lay.objs, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(hfr 344 8 (by decide) (by decide)).1, fun i hi ↦ ((hfr 344 8 (by decide) (by decide)).2 i hi).1⟩
      · exact ⟨(hfr 256 16 (by decide) (by decide)).1, fun i hi ↦ ((hfr 256 16 (by decide) (by decide)).2 i hi).1⟩
      · exact ⟨(hfr 184 8 (by decide) (by decide)).1, fun i hi ↦ ((hfr 184 8 (by decide) (by decide)).2 i hi).1⟩
      · exact ⟨(hfr 192 16 (by decide) (by decide)).1, fun i hi ↦ ((hfr 192 16 (by decide) (by decide)).2 i hi).1⟩
      · exact ⟨(hfr 104 24 (by decide) (by decide)).1, fun i hi ↦ ((hfr 104 24 (by decide) (by decide)).2 i hi).1⟩
    map := fun r hr' ↦ by
      simp only [OpenFolds.Lay.objs, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · exact fun i hi ↦ ((hfr 344 8 (by decide) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((hfr 256 16 (by decide) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((hfr 184 8 (by decide) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((hfr 192 16 (by decide) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((hfr 104 24 (by decide) (by decide)).2 i hi).2
    ent := fun t ht ↦ by
      have ht : t < (groupsM c).length := ht
      obtain ⟨o, -, -, a1, a2, a3, -⟩ := hgr t ht
      refine ⟨?_, ?_, ?_, ?_, fun i hi ↦ (hblk (hent t ht i hi)).1⟩
      · rw [h0]; exact FoldGroup.UsizeAt.wordAt a1
      · show WordAt _ (g 101 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 8) 8 _
        rw [add_add_ofNat]; exact FoldGroup.UsizeAt.wordAt a2
      · show WordAt _ (g 101 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 16) 8 _
        rw [add_add_ofNat]; exact FoldGroup.UsizeAt.wordAt a3
      · show (g 101 + BitVec.ofNat 64 (24 * t)).toNat + 24 ≤ 2 ^ 64
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    entMap := fun t ht i hi ↦ (hblk (hent t ht i hi)).2
    count := fun t ht ↦ (group_mem (hgm t ht)).2
    win := fun t ht ↦ (group_mem (hgm t ht)).1
    slices := by
      refine ⟨(hfr 1048 32 (by decide) (by decide)).1, fun k hk ↦ ?_⟩
      have hk : k = 0 ∨ k = 1 := by omega
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have e62 : (g 62).toNat = (cwM c).size := by
          have := hP.cwLen
          rw [this.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have e55 : (g 55).toNat = c.output.blockWeights.size := by
          rw [hP.bwLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ?_]
          have := hP.bw.2.2.1
          rw [Array.length_toList] at this
          omega
        rcases hk with rfl | rfl
        · refine ⟨?_, ?_⟩
          · show WordAt _ (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 0) 8 (g 61).toNat
            rw [add_add_ofNat, add_add_ofNat]; exact hwv (o := 1048) (i := 61) (by decide)
          · show WordAt _ (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8) 8 (cwM c).size
            rw [add_add_ofNat, add_add_ofNat, ← e62]; exact hwv (o := 1056) (i := 62) (by decide)
        · refine ⟨?_, ?_⟩
          · show WordAt _ (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 0) 8 (g 54).toNat
            rw [add_add_ofNat, add_add_ofNat]; exact hwv (o := 1064) (i := 54) (by decide)
          · show WordAt _ (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8) 8 c.output.blockWeights.size
            rw [add_add_ofNat, add_add_ofNat, ← e55]; exact hwv (o := 1072) (i := 55) (by decide)
      · show FoldsRd c g (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i)
        rw [add_add_ofNat (c.base + BitVec.ofNat 64 1048)]
        exact ((hfr 1048 32 (by decide) (by decide)).2 _ (by omega)).1
    slots := fun t ht ↦ by
      have ht : t < (groupsM c).length := ht
      obtain ⟨o, e1, e2, -, -, -, a4⟩ := hgr t ht
      refine ⟨a4.1, fun x hx ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
      · have hx : x < ((groupsM c).getD t (0, [])).2.length := hx
        have := FoldGroup.UsizeAt.wordAt (a4.2 x hx)
        show WordAt _ (sps.getD t 0 + BitVec.ofNat 64 (8 * x)) 8 (((groupsM c).getD t (0, [])).2.getD x 0)
        rw [List.getD_eq_getElem?_getD (l := ((groupsM c).getD t (0, [])).2), List.getElem?_eq_getElem hx]
        exact this
      · have hx : x < ((groupsM c).getD t (0, [])).2.length := hx
        show FoldsRd c g (sps.getD t 0 + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 i)
        rw [add_add_ofNat]
        obtain ⟨b, hb, hin⟩ := slot_inBlk hP.slots0.2 hP.slots1.2 (fun b hb ↦ hnw b (hslB b hb)) e1 e2
          (inRange_of_lt (sps.getD t 0) (show 8 * x + i < 8 * ((groupsM c).getD t (0, [])).2.length by omega))
        exact (hblk ⟨b, hslB b hb, hin⟩).1
    fit := fun t ht x hx ↦ by
      have ht : t < (groupsM c).length := ht
      have hx : x < ((groupsM c).getD t (0, [])).2.length := hx
      have hs := group_slot he (hgm t ht) (List.getElem_mem hx)
      have e : ((groupsM c).getD t (0, [])).2.getD x 0 = ((groupsM c).getD t (0, [])).2[x] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
      show 64 * ((groupsM c).getD t (0, [])).2.getD x 0 + 64 ≤ ((wtsM c).getD ((groupsM c).getD t (0, [])).1 #[]).size
      have hk := (group_mem (hgm t ht)).1
      have hsz : ((wtsM c).getD ((groupsM c).getD t (0, [])).1 #[]).size = 64 * 2 ^ (shM c).slotLog := by
        rcases (by omega : ((groupsM c).getD t (0, [])).1 = 0 ∨ ((groupsM c).getD t (0, [])).1 = 1) with h | h <;> rw [h]
        · exact ProverAsm.Model.KeccakGkr.size_slotWeights _ _ _ _
        · exact he.bws
      rw [hsz, e]
      omega
    wt := fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have h2 := hP.cw.2.2.1
        rw [Array.length_toList] at h2
        refine ⟨h2, fun i hi o ho ↦ ?_⟩
        have hi : i < (cwM c).size := hi
        have hl := hP.cwLen
        exact ⟨(slice_byte hP.cw hi ho).1, (hblk ⟨_, hcB, inRange_of_lt (g 61) (show 24 * i + o < 24 * (g 60).toNat by omega)⟩).1⟩
      · have h2 := hP.bw.2.2.1
        rw [Array.length_toList] at h2
        refine ⟨h2, fun i hi o ho ↦ ?_⟩
        obtain ⟨h3, h4⟩ := slice_byte hP.bw hi ho
        exact ⟨(hr.rd_get he h4 (he.rdMap _ h4)).trans h3, .inr (.inr h4)⟩ }

end

#guard_axioms foldsLay

end ProverX64V3Clmul.KeccakGkr.Prove
