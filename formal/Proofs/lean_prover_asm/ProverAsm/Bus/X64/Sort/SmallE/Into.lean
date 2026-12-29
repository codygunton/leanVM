module

public import ProverAsm.Bus.X64.Sort.SmallE.Table

/-!
# `small_sort_general<(usize, F192)>`: the edges into the insertions and the merge

At an edge into an insertion cut (`la`, `lb`, `lz`, `ra`, `rb`, `rz`), the merge's loop (`mg`) or its end (`od`), the
target's regions are new (`fresh_head`, `fresh_hole`, `fresh_mg`, `fresh_od`): the locals and the scratch's parts
born, the slice's elements not. `to_cut`: a leaf whose writes beyond the frame lie in the locals, the scratch or the
slice reaches the target, given its aliases and facts. The ghosts each edge sets, by the leaf's registers (`toLa` and
the others), evaluate as `gLa` and the others say.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- The element after `j`. -/
theorem el_succ (b : BitVec 64) (j : Nat) : el b j + BitVec.ofNat 64 32 = el b (j + 1) := by
  rw [addr_add]; congr 2

/-- An element less one. -/
theorem el_pred (b : BitVec 64) {j : Nat} (hj : 1 ≤ j) : el b j + BitVec.ofNat 64 (2 ^ 64 - 32) = el b (j - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← el_succ, BitVec.add_assoc,
    show BitVec.ofNat 64 32 + BitVec.ofNat 64 (2 ^ 64 - 32) = 0#64 by decide, BitVec.add_zero]

theorem ofNat_pred {j : Nat} (hj : 1 ≤ j) :
    BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (2 ^ 64 - 32) = BitVec.ofNat 64 (32 * (j - 1)) := by
  have := el_pred 0#64 hj
  simp only [el, BitVec.zero_add] at this
  exact this

/-- Two elements back. -/
theorem el_pred2 (b : BitVec 64) {p : Nat} (hp : 2 ≤ p) :
    el b p + BitVec.ofNat 64 (2 ^ 64 - 64) = el b (p - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel, ← el_add b j 2, BitVec.add_assoc,
    show BitVec.ofNat 64 (32 * 2) + BitVec.ofNat 64 (2 ^ 64 - 64) = 0#64 by decide, BitVec.add_zero]

theorem ofNat_32add (i : Nat) :
    BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (32 * (i + 1)) := by
  rw [← BitVec.ofNat_add]; congr 1; ring

/-- An element's address with `o + j` split. -/
theorem el_el (b : BitVec 64) (o j : Nat) : el (el b o) j = el b (o + j) := el_add b o j

/-- The element before `j`, from the one past it. -/
theorem pred_of {x b : BitVec 64} {j : Nat} (hj : 1 ≤ j) (h : x + BitVec.ofNat 64 32 = el b j) : x = el b (j - 1) := by
  have e : el b j = el b (j - 1) + BitVec.ofNat 64 32 := by rw [el_succ, Nat.sub_add_cancel hj]
  rw [e] at h
  simpa using congrArg (· - BitVec.ofNat 64 32) h

/-- `l + a`, as `32` less than `l + (a + 32)`. -/
theorem back32 (l : BitVec 64) (a : Nat) : l + BitVec.ofNat 64 a = l + BitVec.ofNat 64 (a + 32) + BitVec.ofInt 64
    (-32) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 from rfl, BitVec.add_zero]

/-- The locals plus `32 i`: the scratch's `[i - 1]` less `32`. -/
theorem lc_32 (m0 : MachineData) {i : Nat} (hi : 1 ≤ i) :
    lc m0 + BitVec.ofNat 64 (32 * i) = el (sp m0) (i - 1) + BitVec.ofInt 64 (-32) := by
  rw [back32, el_sp, show 32 * i + 32 = 64 + 32 * (i - 1) by omega]

/-- The locals plus `32 p`: the scratch's `[p - 2]`. -/
theorem lc_32' (m0 : MachineData) {p : Nat} (hp : 2 ≤ p) : lc m0 + BitVec.ofNat 64 (32 * p) = el (sp m0) (p - 2) := by
  rw [el_sp, show 64 + 32 * (p - 2) = 32 * p by omega]

section
variable [Kraken.Labels] {E : Env}

/-- `n - h`. -/
theorem ev_nh {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 4) hS).eval E = BitVec.ofNat 64 (n - n / 2) := by
  rw [ev_sub, ev_var, ev_hS h4 hn, h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n - n / 2 < 2 ^ 64 by omega)]
  omega

/-- `32 p0`, from the presorted count's low 32 bits. -/
theorem ev_p32 {p0 : Nat} (h31 : E.vars 31 = BitVec.ofNat 64 p0) (hp : p0 = 1 ∨ p0 = 4) :
    (Sym.bin .shl .W32 (.un .trunc .W32 (.var 31)) (.lit 5)).eval E = BitVec.ofNat 64 (32 * p0) := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (E.vars 31)) (BitVec.ofNat 64 5) = _
  rw [h31]
  rcases hp with rfl | rfl <;> decide

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- The frame's region of a cut, in its environment. -/
theorem env0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) {d : MachineData} :
    (A.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
  have h : (A.envAt k g d).regions[0]? = (A.rs[0]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get A.toCut g 0
  rw [h, hA0]; simp [fr, base17 hA]

/-- The fixed ghosts: `n`, `v`. -/
theorem fixed45 (hpre : Pre rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k S xs m0 A P g st) :
    g 4 = BitVec.ofNat 64 xs.length ∧ g 5 = reg m0 .rdi :=
  ⟨(hA.fixed.regs .rsi).trans (rsi_eq hpre), hA.fixed.regs .rdi⟩

/-- **The locals' ghost** of a cut that has them as region `r`, by its alias of RSP. -/
theorem loc_ghost {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) {r : Nat} (h1 : A.rs[r]? = some (18, 64))
    (hal : A.S.aliases.lookup (.ptr 0 (-1608)) = some (r, 0)) : g 18 = lc m0 := by
  have a := hA.m.aliases _ _ _ hal
  have r1 : (A.envAt k g st.data).regions[r]? = some (g 18, 64) := by
    have h : (A.envAt k g st.data).regions[r]? = (A.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
      Cut.regions_get A.toCut g r
    rw [h, h1]; rfl
  rw [z0, Env.base_eq r1, show (Sym.ptr 0 (-1608)) = spS from rfl, ev_spS (env0 hA hA0)] at a
  exact a.symm

/-- The slice's length bound for the insertions. -/
theorem len32 (hpre : Pre rt S σ xs m0) : xs.length ≤ 32 := hpre.2

/-- The left half's length. -/
theorem srcL_length (hpre : Pre rt S σ xs m0) : (srcL xs).length = hl xs := by
  simp only [srcL, hl, List.length_take]; omega

omit [Host] in
theorem srcR_length : (srcR xs).length = xs.length - hl xs := List.length_drop

/-! ## Leaves on the stack -/

/-- A leaf's ranges in regions of the locals and the scratch: outer memory. -/
theorem rest_lc (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env} {rest : List (Nat × Nat × Nat)}
    (hr : ∀ q ∈ rest, ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧ o + q.2.2 ≤ 1608) :
    ∀ a, InLim E rest a → Out S 48 m0 a := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  intro a ⟨q, hq, b, n, hb, h1, h2⟩
  obtain ⟨o, n', hb', ho⟩ := hr q hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [lc_add_toNat (by omega) (by omega)] at h1 h2
  exact out_of_lc hpre hSt (by omega) (by omega)

/-- **A byte of the locals or the scratch a leaf keeps**: outside the frame and the leaf's ranges. -/
theorem lc_keep (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {rest : List (Nat × Nat × Nat)} {j : Nat}
    (hj : j < 1608)
    (hr : ∀ q ∈ rest, ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧ o + q.2.2 ≤ 1608 ∧
      (j < o + q.2.1 ∨ o + q.2.2 ≤ j)) :
    ¬InLim E (frD ++ rest) (lc m0 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  rintro ⟨q, hq, b', n', hb', h1, h2⟩
  rw [List.mem_append] at hq
  rw [lc_add_toNat (by omega) (by omega)] at h1 h2
  rcases hq with hq | hq
  · simp only [frD, List.mem_singleton] at hq
    subst hq
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [rsp_sub (by omega), lc_toNat (by omega)] at h1
    simp only at h1
    omega
  · obtain ⟨o, n, hb, ho, hout⟩ := hr q hq
    rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [lc_add_toNat (by omega) (by omega)] at h1 h2
    omega

/-- **Scratch elements a leaf keeps**: `M` from the scratch's `o`, apart from the leaf's ranges. -/
theorem sc_keep (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) [Kraken.Labels] {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {rest : List (Nat × Nat × Nat)} {o : Nat}
    {M : List TE} (hM : 64 + 32 * (o + M.length) ≤ 1608)
    (hr : ∀ q ∈ rest, ∃ o' n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o', n) ∧ o' + q.2.2 ≤ 1608 ∧
      (64 + 32 * (o + M.length) ≤ o' + q.2.1 ∨ o' + q.2.2 ≤ 64 + 32 * o))
    {d d' : DataMem} (hso : SameOutside d d' (InLim E (frD ++ rest))) (hv : ElemsAt UsizeEAt 32 d (el (sp m0) o) M) :
    ElemsAt UsizeEAt 32 d' (el (sp m0) o) M :=
  ElemsAt.of_eq usizeEAt_local hv fun i hi => by
    rw [el_sp, addr_add]
    refine hso _ (lc_keep hpre hSt h0 (by omega) fun q hq => ?_)
    obtain ⟨o', n, hb, ho, hd⟩ := hr q hq
    exact ⟨o', n, hb, ho, by omega⟩

/-- **A leaf on the stack**: its writes the frame and ranges `rest` of the locals and the scratch: the runtime and
the slice kept, the bytes it may change, its ranges outer memory. -/
theorem lc_leaf (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data)
    {rest : List (Nat × Nat × Nat)}
    (hr : ∀ q ∈ rest, ∃ o n, (A.envAt k g st.data).regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608)
    (hw : writesWithin Sy (frD ++ rest) = true) (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem)
    (hv : EAt st.data (reg m0 .rdi) xs) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (frD ++ rest)) ∧
      ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a := by
  obtain ⟨hS0, hS, hS1⟩ := stk hpre hSt
  have h0 := env0 hA hA0 (d := st.data)
  have hst : ∀ a, InLim (A.envAt k g st.data) (frD ++ rest) a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
    refine inLim_stack fun q hq => ?_
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [frD, List.mem_singleton] at hq
      subst hq
      refine ⟨_, _, h0, ?_, ?_⟩ <;> rw [rsp_sub (by omega)] <;> (try dsimp only) <;> omega
    · obtain ⟨o, n, hb, ho⟩ := hr q hq
      refine ⟨_, _, hb, ?_, ?_⟩ <;> rw [lc_add_toNat (by omega) (by omega), lc_toNat (by omega)] <;> omega
  obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm hw hst hinv hv
  exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', hm.sameOutside_within hA.wf hw,
    fun a h => .inl (rest_lc hpre hSt hr a h)⟩

omit [Host] in
/-- The locals and a part of the scratch at `lc + o`, apart. -/
theorem lc_apart0 (hS0 : 1656 ≤ (rspOf m0).toNat) {o n : Nat} (h : 64 ≤ o) (h2 : o + n ≤ 1608) :
    Apart (lc m0) 64 (lc m0 + BitVec.ofNat 64 o) n ∧ Apart (lc m0 + BitVec.ofNat 64 o) n (lc m0) 64 := by
  unfold Apart
  rw [lc_add_toNat hS0 (by omega)]
  omega

/-- A leaf's range in a region of the slice is the heap part. -/
theorem rest_sl (hpre : Pre rt S σ xs m0) [Kraken.Labels] {E : Env} {r i n lo hi : Nat}
    (hr : E.regions[r]? = some (el (reg m0 .rdi) i, n)) (hhi : 32 * i + hi ≤ 32 * xs.length) {a : BitVec 64}
    (h : InLim E [(r, lo, hi)] a) (g : Nat → BitVec 64) : Hs m0 32 xs.length g a := by
  obtain ⟨q, hq, b, n', hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  have hend := slice_end hpre.1
  rw [el_v_toNat hpre (by omega)] at h1 h2
  show InRange _ _ _
  rw [inRange_iff (by omega)]
  omega

/-! ## New regions -/

/-- **An insertion head's regions are new**: the locals (region 1), `v[i]` (2), the scratch's `[o / 32 - 2 ..)` (3,
`lc + o`). -/
theorem fresh_head (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrs : B.rs = [fr, (18, 64), (34, 32), (35, 64)]) (hborn : B.born = [1, 3])
    (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (g18 : g' 18 = lc m0) {i o : Nat} (hi : i < xs.length)
    (g34 : g' 34 = el (reg m0 .rdi) i) (ho : 64 ≤ o) (ho' : o + 64 ≤ 1608) (g35 : g' 35 = lc m0 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨0, by omega, by rw [g18]; exact (z0 _).symm⟩⟩
    · exact ⟨by decide, fun _ => ⟨i, by omega, g34⟩, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨o, by omega, g35⟩⟩
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    obtain ⟨p2, hp2, rfl, rfl⟩ := regions_of hb2
    have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    rw [hrs] at hp hp2
    rw [hborn] at hbb
    simp only [List.length_cons, List.length_nil] at l1 l2
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
      rcases (by omega : r2 = 1 ∨ r2 = 2 ∨ r2 = 3) with rfl | rfl | rfl <;>
      try first | exact absurd rfl hne | (simp at hbb; done)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      dsimp only
      rw [g18, g35]
      exact (lc_apart0 (by omega) (by omega) (by omega)).1
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      dsimp only
      rw [g18, g35]
      exact (lc_apart0 (by omega) (by omega) (by omega)).2

/-- **An insertion hole's regions are new**: the locals (region 1), the scratch's part at `lc + o` (2). -/
theorem fresh_hole (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {n2 : Nat} (hrs : B.rs = [fr, (18, 64), (35, n2)]) (hborn : B.born = [1, 2])
    (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (g18 : g' 18 = lc m0) {o : Nat} (hn2 : 0 < n2) (ho : 64 ≤ o)
    (ho' : o + n2 ≤ 1608) (g35 : g' 35 = lc m0 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2' hr hr2 hne hb hb2 _ hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨0, by omega, by rw [g18]; exact (z0 _).symm⟩⟩
    · exact ⟨hn2, fun h => absurd (by decide) h, fun _ => ⟨o, by omega, g35⟩⟩
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    obtain ⟨p2, hp2, rfl, rfl⟩ := regions_of hb2
    have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    rw [hrs] at hp hp2
    simp only [List.length_cons, List.length_nil] at l1 l2
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> rcases (by omega : r2 = 1 ∨ r2 = 2) with rfl | rfl <;>
      try exact absurd rfl hne
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      dsimp only
      rw [g18, g35]
      exact (lc_apart0 (by omega) (by omega) (by omega)).1
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      dsimp only
      rw [g18, g35]
      exact (lc_apart0 (by omega) (by omega) (by omega)).2

/-- **The merge's regions are new**: the locals, the four runs' ends in the scratch (born, read only), the output's
two ends in the slice. -/
theorem fresh_mg (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem)
    (hrs : B.rs = [fr, (18, 64), (43, 32), (44, 32), (45, 32), (46, 32), (47, 32), (48, 32)])
    (hborn : B.born = [1, 2, 3, 4, 5]) (hro : B.ro = [2, 3, 4, 5]) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (g18 : g' 18 = lc m0) {a1 a2 a3 a4 k1 k2 : Nat} (h1 : a1 < 48) (h2 : a2 < 48) (h3 : a3 < 48) (h4 : a4 < 48)
    (g43 : g' 43 = el (sp m0) a1) (g44 : g' 44 = el (sp m0) a2) (g45 : g' 45 = el (sp m0) a3)
    (g46 : g' 46 = el (sp m0) a4) (hk1 : k1 < xs.length) (hk2 : k2 < xs.length) (hne : k1 ≠ k2)
    (g47 : g' 47 = el (reg m0 .rdi) k1) (g48 : g' 48 = el (reg m0 .rdi) k2) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne' hb hb2 hro' hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨0, by omega, by rw [g18]; exact (z0 _).symm⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a1, by omega, by rw [g43, el_sp]⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a2, by omega, by rw [g44, el_sp]⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a3, by omega, by rw [g45, el_sp]⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a4, by omega, by rw [g46, el_sp]⟩⟩
    · exact ⟨by decide, fun _ => ⟨k1, by omega, g47⟩, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun _ => ⟨k2, by omega, g48⟩, fun h => absurd h (by decide)⟩
  · have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    simp only [List.length_cons, List.length_nil] at l1 l2
    rw [hro] at hro'
    rw [hborn] at hbb
    obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    obtain ⟨p2, hp2, rfl, rfl⟩ := regions_of hb2
    rw [hrs] at hp hp2
    have hb6 := el_v_toNat hpre (i := k1) (by omega)
    have hb7 := el_v_toNat hpre (i := k2) (by omega)
    have sc : ∀ a, a < 48 → el (sp m0) a = lc m0 + BitVec.ofNat 64 (64 + 32 * a) := fun a _ => el_sp m0 a
    rcases (by omega : r = 1 ∨ (2 ≤ r ∧ r ≤ 5) ∨ r = 6 ∨ r = 7) with rfl | h | rfl | rfl <;>
      rcases (by omega : r2 = 1 ∨ (2 ≤ r2 ∧ r2 ≤ 5) ∨ r2 = 6 ∨ r2 = 7) with rfl | h' | rfl | rfl
    · exact absurd rfl hne'
    · -- the locals and a run's end
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      obtain ⟨a, ha, e⟩ : ∃ a, a < 48 ∧ g' p2.1 = el (sp m0) a ∧ p2.2 = 32 := by
        rcases (by omega : r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5) with rfl | rfl | rfl | rfl <;>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp2 <;> subst hp2
        exacts [⟨a1, h1, g43, rfl⟩, ⟨a2, h2, g44, rfl⟩, ⟨a3, h3, g45, rfl⟩, ⟨a4, h4, g46, rfl⟩]
      dsimp only
      rw [g18, e.1, e.2, sc a ha]
      exact (lc_apart0 (by omega) (by omega) (by omega)).1
    · simp at hbb
    · simp at hbb
    · -- a run's end and the locals
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp2
      subst hp2
      obtain ⟨a, ha, e⟩ : ∃ a, a < 48 ∧ g' p.1 = el (sp m0) a ∧ p.2 = 32 := by
        rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl <;>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp <;> subst hp
        exacts [⟨a1, h1, g43, rfl⟩, ⟨a2, h2, g44, rfl⟩, ⟨a3, h3, g45, rfl⟩, ⟨a4, h4, g46, rfl⟩]
      dsimp only
      rw [g18, e.1, e.2, sc a ha]
      exact (lc_apart0 (by omega) (by omega) (by omega)).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'; omega
    · simp at hbb; omega
    · simp at hbb; omega
    · simp at hbb
    · simp at hbb; omega
    · exact absurd rfl hne'
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      unfold Apart; dsimp only; rw [g47, g48, hb6, hb7]; omega
    · simp at hbb
    · simp at hbb; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
      subst hp hp2
      unfold Apart; dsimp only; rw [g47, g48, hb6, hb7]; omega
    · exact absurd rfl hne'

/-- **The merge's end's regions are new**: the locals, the runs' fronts in the scratch (born, read only), the output's
front in the slice. -/
theorem fresh_od (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrs : B.rs = [fr, (18, 64), (50, 32), (51, 32), (54, 32)])
    (hborn : B.born = [1, 2, 3]) (hro : B.ro = [2, 3]) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (g18 : g' 18 = lc m0) {a1 a2 k1 : Nat} (h1 : a1 < 48) (h2 : a2 < 48) (g50 : g' 50 = el (sp m0) a1)
    (g51 : g' 51 = el (sp m0) a2) (hk1 : k1 < xs.length) (g54 : g' 54 = el (reg m0 .rdi) k1) :
    Fresh2 m0 d (Out S 48 m0) B g' 1 := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  refine fresh_parts hpre hSt hk (by rw [Cut.regions_get, hrs]; simp [fr, g17]) (fun r b n hr hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne' hb hb2 hro' hbb => ?_)
  · obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    rw [hborn]
    rw [hrs] at hp
    rcases r with _ | _ | _ | _ | _ | r
    · omega
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    all_goals first | subst hp | simp at hp
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨0, by omega, by rw [g18]; exact (z0 _).symm⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a1, by omega, by rw [g50, el_sp]⟩⟩
    · exact ⟨by decide, fun h => absurd (by decide) h, fun _ => ⟨64 + 32 * a2, by omega, by rw [g51, el_sp]⟩⟩
    · exact ⟨by decide, fun _ => ⟨k1, by omega, g54⟩, fun h => absurd h (by decide)⟩
  · have l1 := regions_lt (B := B.toCut) hb
    have l2 := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hrs] at l1 l2
    simp only [List.length_cons, List.length_nil] at l1 l2
    rw [hro] at hro'
    rw [hborn] at hbb
    obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
    obtain ⟨p2, hp2, rfl, rfl⟩ := regions_of hb2
    rw [hrs] at hp hp2
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4) with rfl | rfl | rfl | rfl <;>
      try first
        | exact absurd rfl hne'
        | (simp at hbb; done)
        | (simp at hro'; done)
    all_goals simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hp2
    all_goals subst hp hp2; dsimp only
    all_goals first
      | (rw [g18, g50, el_sp]; exact (lc_apart0 (by omega) (by omega) (by omega)).1)
      | (rw [g18, g51, el_sp]; exact (lc_apart0 (by omega) (by omega) (by omega)).1)
      | (rw [g18, g50, el_sp]; exact (lc_apart0 (by omega) (by omega) (by omega)).2)
      | (rw [g18, g51, el_sp]; exact (lc_apart0 (by omega) (by omega) (by omega)).2)

/-! ## Leaves -/

/-- **A leaf to a cut**: its writes past the frame (`rest`) in the locals, the scratch or the slice, the target's
regions new. -/
theorem to_cut {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {σ' : List (Nat × Sym)}
    {rest : List (Nat × Nat × Nat)} (hA : AtP k S xs m0 A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σ' A B 1 Sy (frD ++ rest) = true)
    (hA0 : A.rs[0]? = some fr) (hB0 : B.rs[0]? = some fr) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (hfr : Fresh2 m0 st'.data (Out S 48 m0) B (gOf σ' (A.envAt k g st.data)) 1)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP k S xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have e17 := base17 hA
  have hE0 := env0 hA hA0 (d := st.data)
  have hB0' : (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    have h : (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).regions[0]? =
        (B.rs[0]?).map fun (p : Nat × Nat) => (gOf σ' (A.envAt k g st.data) p.1, p.2) := Cut.regions_get B.toCut _ 0
    rw [h, hB0]; simp only [fr, Option.map_some]; rw [h17, e17]
  refine At2.next_out hA hm hpc hok hfr hal hbd (fun a h => ?_) hP
  rcases h with h | h
  · rw [hdA, ← List.append_assoc] at h
    rcases inLim_append.mp h with h | h
    · rw [hdB]; exact .inl (by rcases inLim_append.mp h with h | h <;> exact frD_move hE0 hB0' h)
    · exact (hrest a h).elim (fun h => .inr (.inr h)) (fun h => .inr (.inl h))
  · exact .inr (.inl h)

end

/-! ## The insertion cuts' aliases -/

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData}

/-- The locals' aliases of a cut whose region 1 they are. -/
theorem al_locA (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) (b1 : E.base 1 = lc m0) :
    ∀ q ∈ locA, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := al_loc h0 b1

/-- A head's aliases: `v[o + i]` (region 2) from `b`, the scratch's `[o + i - 1, o + i + 1)` (region 3) from `s`. -/
theorem al_head {b s : BitVec 64} {o i : Nat} {x y z w : Sym} (hx : x.eval E = b + BitVec.ofNat 64 (32 * i))
    (hy : y.eval E = b + BitVec.ofNat 64 (32 * i)) (hz : z.eval E = s + BitVec.ofNat 64 (32 * i))
    (hw : w.eval E = s + BitVec.ofNat 64 (32 * i)) (hb : b = el (reg m0 .rdi) o)
      (b2 : E.base 2 = el (reg m0 .rdi) (o + i))
    {c : Int} (hs : s + BitVec.ofNat 64 (32 * i) = el (sp m0) (o + i - 1) + BitVec.ofInt 64 c)
    (b3 : E.base 3 = el (sp m0) (o + i - 1)) :
    ∀ q ∈ [(x, 2, (0 : Int)), (y, 2, 0), (z, 3, c), (w, 3, c)], q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [hx, hb, b2, z0, el_add]
  · rw [hy, hb, b2, z0, el_add]
  · rw [hz, hs, b3]
  · rw [hw, hs, b3]

theorem al_la {i : Nat} (hi : 1 ≤ i) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h5 : E.vars 5 = reg m0 .rdi) (h32 : E.vars 32 = BitVec.ofNat 64 i) (h33 : E.vars 33 = BitVec.ofNat 64 (32 * i))
    (b1 : E.base 1 = lc m0) (b2 : E.base 2 = el (reg m0 .rdi) i) (b3 : E.base 3 = el (sp m0) (i - 1)) :
    ∀ q ∈ la.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [la, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  have x32i : (x32 (.var 32)).eval E = BitVec.ofNat 64 (32 * i) := ev_x32n (by rw [ev_var, h32])
  refine al_head (o := 0) (b := reg m0 .rdi) (s := lc m0) ?_ ?_ ?_ ?_ (el0 _).symm (by rw [Nat.zero_add]; exact b2)
    (by rw [Nat.zero_add]; exact lc_32 m0 hi) (by rw [Nat.zero_add]; exact b3) q hq
  · rw [ev_add, ev_var, h5, x32i]
  · rw [ev_add, ev_var, h5, x32i, BitVec.add_comm]
  · rw [ev_add, ev_spS h0, x32i]
  · rw [ev_add, ev_spS h0, ev_var, h33]

theorem al_ra {h i : Nat} (hi : 1 ≤ i) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h41 : E.vars 41 = el (reg m0 .rdi) h) (h42 : E.vars 42 = el (sp m0) h) (h32 : E.vars 32 = BitVec.ofNat 64 i)
    (h33 : E.vars 33 = BitVec.ofNat 64 (32 * i)) (b1 : E.base 1 = lc m0) (b2 : E.base 2 = el (reg m0 .rdi) (h + i))
    (b3 : E.base 3 = el (sp m0) (h + i - 1)) :
    ∀ q ∈ ra.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [ra, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  have x32i : (x32 (.var 32)).eval E = BitVec.ofNat 64 (32 * i) := ev_x32n (by rw [ev_var, h32])
  refine al_head (o := h) (b := el (reg m0 .rdi) h) (s := el (sp m0) h) ?_ ?_ ?_ ?_ rfl b2
    (by rw [el_add, show (32 : Int) = ((32 : Nat) : Int) from rfl, BitVec.ofInt_natCast, el_succ,
      Nat.sub_add_cancel (by omega)]) b3 q hq
  · rw [ev_add, ev_var, h41, x32i]
  · rw [ev_add, ev_var, h41, x32i, BitVec.add_comm]
  · rw [ev_add, ev_var, h42, x32i]
  · rw [ev_add, ev_var, ev_var, h42, h33]

/-- A hole's scratch aliases: `[p - 1]` and `[p - 2]` from `s + 32 p`. -/
theorem al_lb {p : Nat} (hp : 2 ≤ p) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h36 : E.vars 36 = BitVec.ofNat 64 (32 * p)) (b1 : E.base 1 = lc m0) (b2 : E.base 2 = el (sp m0) (p - 2)) :
    ∀ q ∈ lb.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [lb, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  have m36 : (m32 (.var 36)).eval E = BitVec.ofNat 64 (32 * (p - 1)) := by
    rw [m32, ev_addL, ev_var, h36, ofNat_pred (by omega)]
  have e2 : lc m0 + BitVec.ofNat 64 (32 * p) = E.base 2 := by rw [b2, lc_32' m0 hp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (addS spS (.var 36)).eval E = _
    rw [ev_addS, ev_spS h0, ev_var, h36, e2, z0]
  · show (addS spS (m32 (.var 36))).eval E = _
    rw [ev_addS, ev_spS h0, m36, lc_32 m0 (by omega), b2, show p - 1 - 1 = p - 2 by omega]
  · show (addS (.lit 64) (addS spS (m32 (.var 36)))).eval E = _
    rw [ev_addS, ev_addS, ev_spS h0, m36, ev_lit, b2, el_sp]
    show _ = _ + BitVec.ofInt 64 32
    rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 64), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega

theorem al_rb {h p : Nat} (hp : 2 ≤ p) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h42 : E.vars 42 = el (sp m0) h) (h36 : E.vars 36 = BitVec.ofNat 64 (32 * p)) (b1 : E.base 1 = lc m0)
    (b2 : E.base 2 = el (sp m0) (h + (p - 2))) :
    ∀ q ∈ rb.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [rb, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  have m36 : (m32 (.var 36)).eval E = BitVec.ofNat 64 (32 * (p - 1)) := by
    rw [m32, ev_addL, ev_var, h36, ofNat_pred (by omega)]
  have e : ∀ j c, p - 2 + c = j → el (sp m0) h + BitVec.ofNat 64 (32 * j) =
      E.base 2 + BitVec.ofInt 64 ((32 * c : Nat) : Int) := fun j c hj => by
    rw [b2, BitVec.ofInt_natCast, el_add, el_add, ← hj, Nat.add_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (addS (.var 42) (.var 36)).eval E = _
    rw [ev_addS, ev_var, ev_var, h42, h36]; exact e p 2 (by omega)
  · show (addS (.var 42) (m32 (.var 36))).eval E = _
    rw [ev_addS, ev_var, h42, m36]; exact e (p - 1) 1 (by omega)
  · show (addS (m32 (.var 36)) (.var 42)).eval E = _
    rw [ev_addS, ev_var, h42, m36, BitVec.add_comm]; exact e (p - 1) 1 (by omega)

theorem al_lz (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) (b1 : E.base 1 = lc m0)
    (b2 : E.base 2 = sp m0) : ∀ q ∈ lz.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [lz, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  · exact al_spWords h0 (o' := 0) (by rw [b2, sp_lc]; exact BitVec.add_zero _) q hq

theorem al_rz {h : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h42 : E.vars 42 = el (sp m0) h) (b1 : E.base 1 = lc m0) (b2 : E.base 2 = el (sp m0) h) :
    ∀ q ∈ rz.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [rz, List.mem_append] at hq
  rcases hq with hq | hq
  · exact al_locA h0 b1 q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show E.vars 42 = _
    rw [h42, b2, z0]

end

/-! ## The ghosts each edge sets -/

section
variable [Kraken.Labels] {E : Env} {Sy : SState}

theorem gLa {p0 i i32 : Sym} (hr : toLa Sy p0 i i32 = true) :
    gOf (σLa Sy) E 31 = p0.eval E ∧ gOf (σLa Sy) E 32 = i.eval E ∧ gOf (σLa Sy) E 33 = i32.eval E ∧
      gOf (σLa Sy) E 34 = (addS (.var 5) (x32 i)).eval E ∧
      gOf (σLa Sy) E 35 = (addL (addS spS (x32 i)) 32).eval E := by
  simp only [toLa, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rdx).eval E = _; rw [h1]
  · show (rg Sy .r9).eval E = _; rw [h2]
  · show (rg Sy .rcx).eval E = _; rw [h3]
  · show (addS (.var 5) (x32 (rg Sy .r9))).eval E = _; rw [h2]
  · show (addL (addS spS (x32 (rg Sy .r9))) 32).eval E = _; rw [h2]

theorem gRa {i i32 vh sh : Sym} (hr : toRa Sy i i32 vh sh = true) :
    gOf (σRa Sy) E 32 = i.eval E ∧ gOf (σRa Sy) E 33 = i32.eval E ∧ gOf (σRa Sy) E 41 = vh.eval E ∧
      gOf (σRa Sy) E 42 = sh.eval E ∧ gOf (σRa Sy) E 34 = (addS vh (x32 i)).eval E ∧
      gOf (σRa Sy) E 35 = (subL (addS sh (x32 i)) 32).eval E := by
  simp only [toRa, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rdx).eval E = _; rw [h1]
  · show (rg Sy .r9).eval E = _; rw [h2]
  · show (rg Sy .r8).eval E = _; rw [h3]
  · show (rg Sy .rcx).eval E = _; rw [h4]
  · show (addS (rg Sy .r8) (x32 (rg Sy .rdx))).eval E = _; rw [h1, h3]
  · show (subL (addS (rg Sy .rcx) (x32 (rg Sy .rdx))) 32).eval E = _; rw [h1, h4]

/-- Into the left half's inner loop (`σLb`) or hole at `0` (`σLz`). -/
theorem gLh {r10 r11 : Sym} (hr : toLh Sy r10 r11 = true) :
    (gOf (σLb Sy) E 31 = E.vars 31 ∧ gOf (σLb Sy) E 32 = E.vars 32 ∧ gOf (σLb Sy) E 33 = E.vars 33 ∧
      gOf (σLb Sy) E 36 = r11.eval E ∧ gOf (σLb Sy) E 37 = r10.eval E ∧
      gOf (σLb Sy) E 35 = (addS spS r11).eval E) ∧
    (gOf (σLz Sy) E 31 = E.vars 31 ∧ gOf (σLz Sy) E 32 = E.vars 32 ∧ gOf (σLz Sy) E 33 = E.vars 33 ∧
      gOf (σLz Sy) E 37 = r10.eval E ∧ gOf (σLz Sy) E 35 = (Sym.ptr 0 (-1544)).eval E) := by
  simp only [toLh, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr
  have a1 : (rg Sy .rdx).eval E = E.vars 31 := by rw [h1]; rfl
  have a2 : (rg Sy .r9).eval E = E.vars 32 := by rw [h2]; rfl
  have a3 : (rg Sy .rcx).eval E = E.vars 33 := by rw [h3]; rfl
  have a4 : (rg Sy .r10).eval E = r10.eval E := by rw [h4]
  have a5 : (rg Sy .r11).eval E = r11.eval E := by rw [h5]
  have a6 : (addS spS (rg Sy .r11)).eval E = (addS spS r11).eval E := by rw [h5]
  exact ⟨⟨a1, a2, a3, a5, a4, a6⟩, ⟨a1, a2, a3, a4, rfl⟩⟩

/-- Into the right half's inner loop (`σRb`) or hole at `0` (`σRz`). -/
theorem gRh {r10 r14 : Sym} (hr : toRh Sy r10 r14 = true) :
    (gOf (σRb Sy) E 32 = E.vars 32 ∧ gOf (σRb Sy) E 33 = E.vars 33 ∧ gOf (σRb Sy) E 41 = E.vars 41 ∧
      gOf (σRb Sy) E 42 = E.vars 42 ∧ gOf (σRb Sy) E 36 = r14.eval E ∧ gOf (σRb Sy) E 37 = r10.eval E ∧
      gOf (σRb Sy) E 35 = (subL (addS (.var 42) r14) 64).eval E) ∧
    (gOf (σRz Sy) E 32 = E.vars 32 ∧ gOf (σRz Sy) E 33 = E.vars 33 ∧ gOf (σRz Sy) E 41 = E.vars 41 ∧
      gOf (σRz Sy) E 42 = E.vars 42 ∧ gOf (σRz Sy) E 37 = r10.eval E ∧ gOf (σRz Sy) E 35 = E.vars 42) := by
  simp only [toRh, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
  have a1 : (rg Sy .rdx).eval E = E.vars 32 := by rw [h1]; rfl
  have a2 : (rg Sy .r9).eval E = E.vars 33 := by rw [h2]; rfl
  have a3 : (rg Sy .r8).eval E = E.vars 41 := by rw [h3]; rfl
  have a4 : (rg Sy .rcx).eval E = E.vars 42 := by rw [h4]; rfl
  have a5 : (rg Sy .r10).eval E = r10.eval E := by rw [h5]
  have a6 : (rg Sy .r14).eval E = r14.eval E := by rw [h6]
  have a7 : (subL (addS (rg Sy .rcx) (rg Sy .r14)) 64).eval E = (subL (addS (.var 42) r14) 64).eval E := by
    rw [h4, h6]
  exact ⟨⟨a1, a2, a3, a4, a6, a5, a7⟩, ⟨a1, a2, a3, a4, a5, a4⟩⟩

theorem gMg {rf lb : Sym} (hr : toMg Sy rf lb = true) :
    gOf (σMg Sy) E 43 = (Sym.ptr 0 (-1544)).eval E ∧ gOf (σMg Sy) E 44 = rf.eval E ∧ gOf (σMg Sy) E 45 = lb.eval E ∧
      gOf (σMg Sy) E 46 = (addL (addS spS (x32 (.var 4))) 32).eval E ∧ gOf (σMg Sy) E 47 = E.vars 5 ∧
      gOf (σMg Sy) E 48 = (addF (2 ^ 64 - 32) (addS (.var 5) (x32 (.var 4)))).eval E ∧
      gOf (σMg Sy) E 49 = hS.eval E := by
  simp only [toMg, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (rg Sy .rdx).eval E = _; rw [h1]
  · show (rg Sy .rcx).eval E = _; rw [h2]
  · show (rg Sy .r13).eval E = _; rw [h3]
  · show (rg Sy .r8).eval E = _; rw [h4]
  · show (rg Sy .r9).eval E = _; rw [h5]; rfl
  · show (rg Sy .r10).eval E = _; rw [h6]
  · show (rg Sy .rsi).eval E = _; rw [h7]

end

end

end ProverAsm.Bus.X64.Sort.SmallE
