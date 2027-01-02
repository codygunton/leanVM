module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsQuot
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanModel
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddPush
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitProve
public import ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve

/-!
# `Witness::prove`'s sums dispatch: the job's memory at the head (x86-64)

- `layM`: the job's layout (`StepSums.Layout`) in `prove`'s frame and blocks; `slotPtrs`: the groups' slots' pointers;
- `JobSrc`: where a byte that the job reads lies: the frame's words, the run's blocks, the bytes that `prove` only reads, `memset`'s GOT slot;
- `SumsHead`, `sumsHead_of`: at the head (`c1018`) the job's invariant holds, each byte it reads is a `JobSrc`, the buffer is zero.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout JobEnv Inv Reads RdG Bytes)

@[expose] public section

/-- **The sums job's layout**: its words in the frame, the groups', the folds' and the sums' blocks (ghosts `101`, `108`, `82`), `committed`. -/
def layM [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64)) (sps : List (BitVec 64)) : Layout where
  e := c.base + BitVec.ofNat 64 184
  pr := c.base + BitVec.ofNat 64 344
  fr := c.base + BitVec.ofNat 64 568
  f := c.base + BitVec.ofNat 64 592
  view := c.base + BitVec.ofNat 64 360
  np := c.base + BitVec.ofNat 64 336
  buf := g 82
  sh := shM c
  gv := c.base + BitVec.ofNat 64 104
  gp := g 101
  gs := groupsM c
  sps := sps
  fv := c.base + BitVec.ofNat 64 256
  fp := g 108
  tns := tns
  wts := wtsM c
  cp := reg c.m0 .rcx
  committed := c.committed
  vt := sumsVt
  tramp := sumsTramp

/-- A frame byte that the job reads: in the words from `104` to `632`, none of the lock's slot (`312`). -/
def JobFrame [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  c.base.toNat + 104 ≤ q.toNat ∧ q.toNat < c.base.toNat + 632 ∧ ¬ (c.base.toNat + 312 ≤ q.toNat ∧ q.toNat < c.base.toNat + 320)

/-- **Where a byte that the job reads lies.** -/
def JobSrc [Kraken.Labels] (c : Call) (bl : List Region) (q : BitVec 64) : Prop :=
  JobFrame c q ∨ (∃ b ∈ bl, InRange b.1 b.2 q) ∨ c.Rd q

/-- **The sums job at the dispatch's head**, in memory `d`. -/
structure SumsHead [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64)) (sps : List (BitVec 64)) (d : MachineData) : Prop where
  folds : FoldsT c g tns d
  run : MidRun c (sumsBl c g :: blkF c g tns) d
  env : JobEnv (layM c g tns sps) d.dmem
  src : ∀ q, Reads (layM c g tns sps) q → JobSrc c (blkF c g tns) q
  zero : ∀ i < 48 * nM c, d.dmem.get? (g 82 + BitVec.ofNat 64 i) = some 0

end

public section

/-! ## The groups' slots -/

open ProverAsm.Model.KeccakGkr in
theorem mem_splitGroups : ∀ (fuel : Nat) (l : List Nat), ∀ g ∈ splitGroups fuel l, ∀ s ∈ g, s ∈ l
  | 0, _, g, hg => by simp [splitGroups] at hg
  | _ + 1, [], g, hg => by simp [splitGroups] at hg
  | fuel + 1, a :: l, g, hg => fun s hs ↦ by
    rw [splitGroups] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_of_mem_take hs
    · exact List.mem_of_mem_drop (mem_splitGroups fuel _ g hg s hs)

variable [Kraken.Labels] {c : Call}

/-- A group's table is one of the two, its slots that table's weighted ones, below `2 ^ slot_log`. -/
theorem group_slot (he : Entry c) {x : Nat × List Nat} (hx : x ∈ groupsM c) {s : Nat} (hs : s ∈ x.2) : s < 2 ^ (shM c).slotLog := by
  unfold groupsM ProverAsm.Model.KeccakGkr.stepGroups at hx
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  have h1 := mem_splitGroups _ _ l hl s hs
  have h2 := ProverAsm.Model.KeccakGkr.lt_of_mem_slotsUpto h1
  have hk : k < 2 := List.mem_range.mp hk
  have hsz : ((wtsM c).getD k #[]).size = 64 * 2 ^ (shM c).slotLog := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ProverAsm.Model.KeccakGkr.size_slotWeights _ _ _ _
    · exact he.bws
  rw [hsz] at h2
  omega

omit [Kraken.Labels] in
/-- A byte of the first entries of a `Vec` is in its block. -/
theorem mem_capBl {b cap : BitVec 64} {size n : Nat} (hn : n ≤ cap.toNat) {q : BitVec 64} (hq : InRange b (size * n) q) :
    ∃ r ∈ capBl b cap size, InRange r.1 r.2 q := by
  unfold capBl
  by_cases h : cap = 0
  · subst h
    have : n = 0 := by simpa using hn
    subst this
    unfold InRange at hq
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := Nat.mul_le_mul_left size hn
    unfold InRange at hq ⊢
    exact Nat.lt_of_lt_of_le hq this

omit [Kraken.Labels] in
/-- **A group's slots lie in its table's block.** -/
theorem slot_inBlk {g : Nat → BitVec 64} (h0 : (slotsM c 0).length ≤ (g 104).toNat) (h1 : (slotsM c 1).length ≤ (g 106).toNat)
    (hnw : ∀ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, NoWrap b.1 b.2) {x : Nat × List Nat} {sp : BitVec 64} {o : Nat}
    (e1 : sp = slotsBuf g x.1 + BitVec.ofNat 64 (8 * o)) (e2 : o + x.2.length ≤ (slotsM c x.1).length) {q : BitVec 64}
    (hq : InRange sp (8 * x.2.length) q) : ∃ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, InRange b.1 b.2 q := by
  have hlen : ∀ {cap : BitVec 64} {m : Nat}, o + x.2.length ≤ m → m ≤ cap.toNat → ∀ b : BitVec 64,
      (∀ r ∈ capBl b cap 8, NoWrap r.1 r.2) → sp = b + BitVec.ofNat 64 (8 * o) → ∃ r ∈ capBl b cap 8, InRange r.1 r.2 q := fun {cap m} h1 h2 b hb e ↦ by
    have hpos' : 0 < x.2.length := by unfold InRange at hq; omega
    have hc0 : cap ≠ 0 := by rintro rfl; simp at h2; omega
    have hnw' : NoWrap b (8 * cap.toNat) := by
      refine hb (b, 8 * cap.toNat) ?_
      unfold capBl
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc0)]
      exact List.mem_singleton_self _
    refine mem_capBl (size := 8) (n := cap.toNat) (Nat.le_refl _) ?_
    rw [e] at hq
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  by_cases hk0 : x.1 = 0
  · rw [hk0] at e1 e2
    obtain ⟨b, hb, hin⟩ := hlen e2 h0 (g 103) (fun r hr ↦ hnw r (List.mem_append_left _ hr)) e1
    exact ⟨b, List.mem_append_left _ hb, hin⟩
  · by_cases hk1 : x.1 = 1
    · rw [hk1] at e1 e2
      obtain ⟨b, hb, hin⟩ := hlen e2 h1 (g 105) (fun r hr ↦ hnw r (List.mem_append_right _ hr)) e1
      exact ⟨b, List.mem_append_right _ hb, hin⟩
    · simp only [slotsM_ge2 (c := c) (k := x.1) (by omega), List.length_nil] at e2
      unfold InRange at hq
      omega

omit [Kraken.Labels] in
/-- **The groups with their slots' pointers.** -/
theorem slotPtrs {d : DataMem} {a : BitVec 64} {gs : List (Nat × List Nat)} {sb : Nat → BitVec 64} {len : Nat → Nat} (h : GroupsAt d a gs sb len) :
    ∃ sps : List (BitVec 64), sps.length = gs.length ∧ ∀ i < gs.length, ∃ o, sps.getD i 0 = sb (gs.getD i (0, [])).1 + BitVec.ofNat 64 (8 * o) ∧
      o + (gs.getD i (0, [])).2.length ≤ len (gs.getD i (0, [])).1 ∧ UsizeAt d (a + BitVec.ofNat 64 (24 * i)) (gs.getD i (0, [])).1 ∧
      UsizeAt d (a + BitVec.ofNat 64 (24 * i + 8)) (sps.getD i 0).toNat ∧
      UsizeAt d (a + BitVec.ofNat 64 (24 * i + 16)) (gs.getD i (0, [])).2.length ∧ UsizesAt d (sps.getD i 0) (gs.getD i (0, [])).2 := by
  choose sp o h1 h2 h3 h4 h5 h6 using h.2
  refine ⟨List.ofFn fun i : Fin gs.length ↦ sp i.1 i.2, List.length_ofFn, fun i hi ↦ ⟨o i hi, ?_⟩⟩
  have e1 : (List.ofFn fun i : Fin gs.length ↦ sp i.1 i.2).getD i 0 = sp i hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]
  have e2 : gs.getD i (0, []) = gs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [e1, e2]
  exact ⟨h1 i hi, h2 i hi, h3 i hi, h4 i hi, h5 i hi, h6 i hi⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The sums job at the dispatch's head.** -/
theorem sumsHead_of (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st (rtRel (RelC c))) : ∃ tns sps, SumsHead c g tns sps st.data := by
  obtain ⟨⟨hS, hz⟩, htasks, hchunk⟩ := hA.p
  have hP := hS.p
  obtain ⟨tns, hF, hrun⟩ := hS.run
  obtain ⟨sps, hsl, hgr⟩ := slotPtrs hP.groups
  obtain ⟨⟨lines, σc, hr⟩, hpos, hap⟩ := hrun
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  have hge := nM_ge he
  let env := c1018.envAt k g st.data
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hv : ∀ j, env.vars j = g j := fun _ ↦ rfl
  have hN : nS.eval env = BitVec.ofNat 64 (nM c) := sumsN_eval he hP.k.g31
  have hNt : (BitVec.ofNat 64 (nM c)).toNat = nM c := by rw [BitVec.toNat_ofNat]; omega
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval env = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show env.base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hb0, BitVec.ofInt_natCast]
  have hw := fun {o : Nat} {v : Sym} (h : (⟨0, o, 8, v⟩ : Write) ∈ c1018.words) ↦ At2.wordAt0 hA hb0 h
  have hg2 : g 2 = reg c.m0 .rcx := hA.fixed.regs .rcx
  have hg8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have e0 : ∀ a : BitVec 64, ∀ o i : Nat, ∀ x : BitVec 64, x = BitVec.ofNat 64 i → a + BitVec.ofNat 64 o + x = a + BitVec.ofNat 64 (o + i) := fun a o i x h ↦ by
    rw [h, add_add_ofNat]
  -- The bytes that `prove` only reads are as at the entry.
  have hrd : ∀ {p}, c.Rd p → st.data.dmem.get? p = c.m0.dmem.get? p := fun hp ↦ hr.rd_get he hp (he.rdMap _ hp)
  have hconst : ∀ {l : Label} {n v : Nat}, ConstAt c.Rd c.m0.dmem l n v → ConstAt (fun _ ↦ True) st.data.dmem l n v := fun h ↦
    ⟨h.1.of_agree fun i hi ↦ hrd (h.2.2 i hi), h.2.1, fun _ _ ↦ trivial⟩
  have hblk : ∀ b ∈ blkF c g tns, b ∈ sumsBl c g :: blkF c g tns := fun b hb ↦ List.mem_cons_of_mem _ hb
  have hnw : ∀ b ∈ blkF c g tns, NoWrap b.1 b.2 := fun b hb ↦ hr.blockNw (hblk b hb)
  have hgl : (groupsM c).length ≤ (g 100).toNat := hP.groupsLen.2
  have hg107 : (groupsM c).length ≤ (g 107).toNat := by
    rw [hF.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 100).isLt; omega)]
  have h702 : ∀ b ∈ blk702 c g, b ∈ blkF c g tns := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  -- A group's slots are in its table's block.
  have hnwS : ∀ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, NoWrap b.1 b.2 := fun b hb ↦ hnw b (h702 b (by
    unfold blk702
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
    · exact List.mem_append_left _ (List.mem_append_right _ hb)))
  have hslot : ∀ i < (groupsM c).length, ∀ q, InRange (sps.getD i 0) (8 * ((groupsM c).getD i (0, [])).2.length) q →
      ∃ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, InRange b.1 b.2 q := fun i hi q hq ↦ by
    obtain ⟨o, e1, e2, -⟩ := hgr i hi
    exact slot_inBlk hP.slots0.2 hP.slots1.2 hnwS e1 e2 hq
  have hslB : ∀ b ∈ capBl (g 103) (g 104) 8 ++ capBl (g 105) (g 106) 8, b ∈ blk702 c g := fun b hb ↦ by
    unfold blk702
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
  have hfv : ∀ q, InRange (g 108) (56 * (groupsM c).length) q → ∃ b ∈ capBl (g 108) (g 107) 56, InRange b.1 b.2 q := fun q hq ↦ mem_capBl hg107 hq
  have hcomL : c.committed.toList.length = c.committed.size := Array.length_toList
  have hcom : ∀ q, InRange (reg c.m0 .rcx) (8 * c.committed.size) q → c.Rd q := fun q hq ↦ by
    obtain ⟨-, -, hnw', hel⟩ := he.committed.2
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨-, -, hR⟩ := hel (j / 8) (by rw [hcomL]; omega)
    have := hR (j % 8) (Nat.mod_lt _ (by decide))
    change c.Rd (BitVec.ofNat 64 ((reg c.m0 .rcx).toNat + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8)) at this
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_add_ofNat, Nat.div_add_mod] at this
    exact this
  have hblN : ∀ b ∈ blkF c g tns, ∀ q, InRange b.1 b.2 q → ¬ c.Rd q := fun b hb q hq hR ↦ (hr.rdByte he hR (he.rdMap _ hR)).2 b (hblk b hb) hq
  have hgotB : ∀ b ∈ sumsBl c g :: blkF c g tns, GotApart b.1 b.2 := fun b hb ↦ hr.frame.rtAt.2.2.2.1 b (hr.blocks b hb).1
  have hsz : ∀ x ∈ groupsM c, ∀ s ∈ x.2, (s + 1) * nM c ≤ c.committed.size := fun x hx s hs ↦ by
    have h1 := group_slot he hx hs
    have h2 : c.committed.size = 2 ^ (shM c).slotLog * nM c := by
      rw [he.block, Nat.pow_add, Nat.mul_comm]; rfl
    rw [h2]
    exact Nat.mul_le_mul_right _ h1
  refine ⟨tns, sps, hF, ⟨⟨lines, σc, hr⟩, hpos, hap⟩, ?_, fun q hq ↦ ?_, hz⟩
  · exact {
      e := by have := hw (o := 184) (v := .ptr 0 344) (by decide); rwa [show (Sym.ptr 0 344).eval env = _ from hptr 344] at this
      pr := by
        refine ⟨?_, ?_⟩
        · have := hw (o := 344) (v := .ptr 0 568) (by decide); rwa [show (Sym.ptr 0 568).eval env = _ from hptr 568] at this
        · have := hw (o := 352) (v := .ptr 0 360) (by decide); rwa [show (Sym.ptr 0 360).eval env = _ from hptr 360, ← e0 c.base 344 8 8#64 rfl] at this
      fr := by have := hw (o := 568) (v := .ptr 0 592) (by decide); rwa [show (Sym.ptr 0 592).eval env = _ from hptr 592] at this
      f := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have := hw (o := 592) (v := .ptr 0 104) (by decide); rwa [show (Sym.ptr 0 104).eval env = _ from hptr 104] at this
        · have := hw (o := 600) (v := .ptr 0 256) (by decide); rwa [show (Sym.ptr 0 256).eval env = _ from hptr 256, ← e0 c.base 592 8 8#64 rfl] at this
        · have := hw (o := 608) (v := .var 2) (by decide); rwa [show (Sym.var 2).eval env = _ from hg2, ← e0 c.base 592 16 16#64 rfl] at this
        · have := hw (o := 616) (v := .var 8) (by decide)
          rwa [show (Sym.var 8).eval env = _ from hg8, he.committed.1, ← e0 c.base 592 24 24#64 rfl] at this
        · have := hw (o := 624) (v := .ptr 0 336) (by decide); rwa [show (Sym.ptr 0 336).eval env = _ from hptr 336, ← e0 c.base 592 32 32#64 rfl] at this
      view := by
        refine ⟨?_, ?_, ?_⟩
        · exact hw (o := 360) (v := .var 82) (by decide)
        · have := hw (o := 368) (v := .var 122) (by decide)
          rw [show (Sym.var 122).eval env = _ from hchunk, ← e0 c.base 360 8 8#64 rfl] at this
          rwa [show (layM c g tns sps).w = (512#64 : BitVec 64).toNat from Nat.min_eq_left hge]
        · have := hw (o := 376) (v := nS) (by decide)
          rwa [show nS.eval env = _ from hN, hNt, ← e0 c.base 360 16 16#64 rfl] at this
      np := by have := hw (o := 336) (v := nS) (by decide); rwa [show nS.eval env = _ from hN, hNt] at this
      n_pos := Nat.two_pow_pos _
      gv := by
        refine ⟨?_, ?_⟩
        · have := hw (o := 112) (v := .var 101) (by decide); rwa [← e0 c.base 104 8 8#64 rfl] at this
        · have := hw (o := 120) (v := .var 102) (by decide)
          rwa [show (Sym.var 102).eval env = _ from hP.groupsLen.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 100).isLt; omega),
            ← e0 c.base 104 16 16#64 rfl] at this
      gs := rfl
      sps := hsl
      groups := ⟨hP.groups.1, fun i hi ↦ by obtain ⟨_, -, -, a, b, c', d'⟩ := hgr i hi; exact ⟨a, b, c', d'⟩⟩
      fv := by
        refine ⟨?_, ?_⟩
        · have := hw (o := 264) (v := .var 108) (by decide); rwa [← e0 c.base 256 8 8#64 rfl] at this
        · have := hw (o := 272) (v := .var 102) (by decide)
          rwa [show (Sym.var 102).eval env = _ from hP.groupsLen.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 100).isLt; omega),
            ← e0 c.base 256 16 16#64 rfl] at this
      tns := hF.1
      folds := ⟨hF.2.2.1, fun i hi ↦ by
        have hi : i < (groupsM c).length := hi
        have hi' : i < tns.length := by rw [hF.1]; exact hi
        have := hF.2.2.2 i hi hi'
        show FoldAt _ _ (rowM c ((groupsM c).getD i (0, []))) (tns.getD i (0, 0)).1 (tns.getD i (0, 0)).2
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          Option.getD_some]⟩
      committed := by
        obtain ⟨a1, a2, a3, a4⟩ := he.committed.2
        refine ⟨a1, a2, a3, fun i hi ↦ ?_⟩
        obtain ⟨k1, k2, k3⟩ := a4 i hi
        exact ⟨k1, fun j hj ↦ (hrd (k3 j (by simpa [ProverAsm.Statement.leBytes] using hj))).trans (k2 j hj), fun _ _ ↦ trivial⟩
      foldNw := fun b hb ↦ hnw b (List.mem_append_right _ hb)
      slots := hsz
      nLog9 := he.shape.nLog_ge
      perm := hconst he.perm
      masks := fun N hN ↦ hconst (he.masks N hN)
      nw := by
        have : ∀ o n : Nat, o + n ≤ 2008 → NoWrap (c.base + BitVec.ofNat 64 o) n := fun o n h ↦ by
          unfold NoWrap
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
        exact ⟨this _ _ (by decide), this _ _ (by decide), this _ _ (by decide), this _ _ (by decide), this _ _ (by decide), this _ _ (by decide),
          this _ _ (by decide), this _ _ (by decide)⟩
      slAp := fun i hi q hq ↦ by
        obtain ⟨b, hb, hin⟩ := hslot i hi q hq
        have hb7 := hslB b hb
        have hapF : ∀ r ∈ capBl (g 108) (g 107) 56 ++ ((groupsM c).zip tns).flatMap (fun x ↦ foldBl (rowM c x.1) x.2), Apart b.1 b.2 r.1 r.2 := fun r hr' ↦ by
          have h1 := (List.pairwise_cons.mp hap).2
          unfold blkF at h1
          rw [List.append_assoc] at h1
          exact (List.pairwise_append.mp h1).2.2 b hb7 r hr'
        have hnin : ∀ r ∈ capBl (g 108) (g 107) 56 ++ ((groupsM c).zip tns).flatMap (fun x ↦ foldBl (rowM c x.1) x.2), ¬ InRange r.1 r.2 q := fun r hr' hx ↦ by
          have hrb : r ∈ blkF c g tns := by
            unfold blkF
            rw [List.append_assoc]
            exact List.mem_append_right _ hr'
          exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hapF r hr') (hnw b (h702 b hb7)) (hnw r hrb) hx hin
        rintro (h | ⟨r, hr', h⟩ | h | ⟨N, hN, h⟩ | h)
        · obtain ⟨r, hr', hx⟩ := hfv q h
          exact hnin r (List.mem_append_left _ hr') hx
        · exact hnin r (List.mem_append_right _ hr') h
        · exact hblN b (h702 b hb7) q hin (hcom q h)
        · refine hblN b (h702 b hb7) q hin ?_
          have := (he.masks N hN).2.2 0 (by decide)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← h] at this
        · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
          exact hgotB b (hblk b (h702 b hb7)) "memset" (by simp [runtimeSyms]) j hj hin }
  · -- where each byte lies
    have hfrm : ∀ o n : Nat, 104 ≤ o → o + n ≤ 632 → (o + n ≤ 312 ∨ 320 ≤ o) → InRange (c.base + BitVec.ofNat 64 o) n q → JobSrc c (blkF c g tns) q := fun o n h1 h2 h3 hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      rw [add_add_ofNat]
      refine .inl ?_
      unfold JobFrame
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have hbl : (∃ b ∈ blkF c g tns, InRange b.1 b.2 q) → JobSrc c (blkF c g tns) q := fun h ↦ .inr (.inl h)
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | ⟨i, hi, hq⟩ | hq | hq | ⟨b, hb, hq⟩ | hq | hq | ⟨N, hN, rfl⟩
    · exact hfrm 184 8 (by decide) (by decide) (by decide) hq
    · exact hfrm 344 16 (by decide) (by decide) (by decide) hq
    · exact hfrm 568 8 (by decide) (by decide) (by decide) hq
    · exact hfrm 592 40 (by decide) (by decide) (by decide) hq
    · exact hfrm 360 24 (by decide) (by decide) (by decide) hq
    · exact hfrm 336 8 (by decide) (by decide) (by decide) hq
    · exact hfrm 104 24 (by decide) (by decide) (by decide) hq
    · obtain ⟨b, hb, hin⟩ := mem_capBl hgl hq
      exact hbl ⟨b, h702 b (List.mem_append_right _ hb), hin⟩
    · obtain ⟨b, hb, hin⟩ := hslot i hi q hq
      exact hbl ⟨b, h702 b (hslB b hb), hin⟩
    · exact hfrm 256 24 (by decide) (by decide) (by decide) hq
    · obtain ⟨b, hb, hin⟩ := hfv q hq
      exact hbl ⟨b, List.mem_append_left _ (List.mem_append_right _ hb), hin⟩
    · exact hbl ⟨b, List.mem_append_right _ hb, hq⟩
    · exact .inr (.inr (hcom q hq))
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact .inr (.inr (he.perm.2.2 j hj))
    · have := (he.masks N hN).2.2 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact .inr (.inr this)

end

#guard_axioms sumsHead_of

end ProverX64V3Clmul.KeccakGkr.Prove
