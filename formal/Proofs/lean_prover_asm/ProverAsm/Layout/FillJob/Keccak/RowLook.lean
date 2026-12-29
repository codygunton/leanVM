module

public import ProverAsm.Layout.FillJob.Keccak.RowEdge
public import ProverAsm.Layout.FillJob.Block.Reduce
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Layout.FillJob.Keccak.RowProd

/-!
# `KECCAK`'s rows: a lookup from the cut before it, once for every `g_at`

The code inlines 43 `g_at`s in a row. From a cut that holds the `i`-th one's word (`Ph`: about to load `gpow[x]` or
`TABLES.0[x]`, or past `clmul`), the walk stores it and starts the next one, `i'`: it stops at a panic, calls
`OnceLock::initialize` under a test that fails, or reaches one of three cuts of `i'` (`Nx`): `gpow[x]`'s load,
`TABLES.0[x]`'s load, both tables' loads. `lkChk` checks a walk for that, leaf by leaf; `look_step` is the step of
any cut whose walk passes it.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff)
open ProverAsm.Bus.X64.Coarsen (add64)

@[expose] public section

/-- Where a lookup's code is: before its `gpow[x]` load, before both tables' loads, past `clmul`, before its
`TABLES.0[x]` load, inside the inlined product (its value `v`); or before a
lookup, with no word (`N`). -/
inductive Ph where
  | G
  | T
  | M
  | Z
  | R (v : Sym)
  | N
  deriving DecidableEq

/-- The value the code stores at `ph` for the lookup's word `v`. -/
def Ph.res (v : Val) : Ph → List (Sym × Val)
  | .G | .Z => [(.load 25 0 8, v)]
  | .M => [(redS (.var 100) (.var 103), v)]
  | .R p => [(p, v)]
  | .T | .N => []

/-- The expressions whose values a cut with the table `T` gives. -/
def known (T : List (Nat × Val)) (r : List (Sym × Val)) : List (Sym × Val) :=
  r ++ T.map (fun p => (.var p.1, p.2)) ++ [(.var 44, .glen), (.var 43, .gptr)] ++
    statL.map fun p => (.load p.1 p.2.1 p.2.2.1, p.2.2.2)

/-- The next lookup: its index (`Job.ix`), its three cuts and their tables. -/
structure Nx where
  i : Nat
  G : Cut2
  T : Cut2
  Z : Cut2
  tG : List (Nat × Val)
  tT : List (Nat × Val)
  tZ : List (Nat × Val)

/-- The panics' directives. -/
def stops : List Nat := [2598, 2605, 2619, 2704, 2711]

/-- `B`'s table from the values known at the edge. -/
def valsOk (σ : List (Nat × Sym)) (K : List (Sym × Val)) (T : List (Nat × Val)) : Bool :=
  T.all fun p => K.contains (sv σ p.1, p.2)

/-- The address of word `x` past the buffer `b`. -/
def wordS (b x : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 x (.lit 8))

/-- A panic at a bound check of `TABLES`' buffers: the length read is above the index. -/
def tblStop (e hi : Sym) (l : Leaf) : Bool :=
  (l.conds.contains (.cmp .eq .W32 hi (.lit 0), true) && l.conds.contains (leS (.load 5 16 8) e, true)) ||
    l.conds.contains (leS (.load 5 16 8) (loIx e), true) || l.conds.contains (leS (.load 5 40 8) hi, true)

/-- **A leaf of a lookup's walk** from `A`: the next index `e`, its high half `hi`, `gpow`'s length `ln`. -/
def lkLeaf (A : Cut2) (K : List (Sym × Val)) (e hi ln : Sym) (N : Nx) (l : Leaf) : Bool :=
  match l.stop with
  | .call _ r => l.conds.contains (onceS, true) && Nat.beq A.ret r
  | .at n =>
    (stops.contains n && tblStop e hi l) ||
    (Nat.beq n N.G.i && (l.conds.contains (leS ln e, false) || l.conds.contains (gtS ln e, true)) &&
      rowEdgeOk (kσ A N.G l.S) A N.G l.S && valsOk (kσ A N.G l.S) K N.tG &&
      sv (kσ A N.G l.S) 28 == wordS (.var 43) e) ||
    (Nat.beq n N.Z.i && (l.conds.contains (leS ln e, true) || l.conds.contains (gtS ln e, false)) &&
      l.conds.contains (.cmp .eq .W32 hi (.lit 0), true) &&
      rowEdgeOk (kσ A N.Z l.S) A N.Z l.S && valsOk (kσ A N.Z l.S) K N.tZ &&
      sv (kσ A N.Z l.S) 28 == wordS (.load 5 8 8) e) ||
    (Nat.beq n N.T.i && (l.conds.contains (leS ln e, true) || l.conds.contains (gtS ln e, false)) &&
      rowEdgeOk (kσ A N.T l.S) A N.T l.S && valsOk (kσ A N.T l.S) K N.tT &&
      sv (kσ A N.T l.S) 28 == wordS (.load 5 8 8) (loIx e) && sv (kσ A N.T l.S) 29 == wordS (.load 5 32 8) hi)
  | _ => false

/-- **A lookup's walk** passes. -/
def lkChk (A : Cut2) (K : List (Sym × Val)) (e hi ln : Sym) (N : Nx) (lv : List Leaf) : Bool :=
  rowCut A && rowCut N.G && rowCut N.T && rowCut N.Z && N.G.rs.drop 25 == [(28, 8)] && N.Z.rs.drop 25 == [(28, 8)] &&
    N.T.rs.drop 25 == [(28, 8), (29, 8)] && K.contains (e, .ix N.i) && K.contains (ln, .glen) &&
    (hi == hiIx e || hi == .bin .shr .W32 e (.lit 16)) && lv.all (lkLeaf A K e hi ln N)

section
variable [Kraken.Labels]

/-- No more facts of the frame. -/
abbrev noF : Nat → (Nat → BitVec 64) → MachineData → Prop := fun _ _ _ => True

/-- The 8 bytes at ghost `x` hold `w`. -/
def Ld8 (x : Nat) (w : BitVec 64) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∀ u < 8, m.dmem.get? (g x + BitVec.ofNat 64 u) = some (Sym.byteOf w u)

/-- What a lookup's cut holds of its word `v`. -/
def Ph.F (v : BitVec 64) (g : Nat → BitVec 64) (m : MachineData) : Ph → Prop
  | .G | .Z => Ld8 28 v g m
  | .T => ∃ a b, Ld8 28 a g m ∧ Ld8 29 b g m ∧ NativeRustcVm.Field.kmul a b = v
  | .M => reduceTail (g 100) (g 103) = v
  | .N => True
  | .R _ => ∃ a b, g 102 = a ∧ g 115 = b ∧ g 300 = b.reverse ∧ g 301 = a.reverse ∧ NativeRustcVm.Field.kmul a b = v

/-- **At a lookup's cut**: the row's facts, the table's, more facts `X` of the frame, the lookup's word. -/
def LkAt (J : Job) (i : Nat) (T : List (Nat × Val)) (X : Nat → (Nat → BitVec 64) → MachineData → Prop) (ph : Ph)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ j, RowIn J j g m ∧ Vals J j T g ∧ X j g m ∧ ph.F (J.val j (.gw i)) g m

end

/-- **At a cut of the next lookup**, of the same row. -/
def AtNx [Host] (J : Job) (k : Nat) (N : Nx) (X : Nat → (Nat → BitVec 64) → MachineData → Prop)
    (g' : Nat → BitVec 64) (st' : MachineState) : Prop :=
  At2 k J.m0 8 J.Out H0 N.G (LkAt J N.i N.tG X .G) g' st' ∨ At2 k J.m0 8 J.Out H0 N.T (LkAt J N.i N.tT X .T) g' st' ∨
    At2 k J.m0 8 J.Out H0 N.Z (LkAt J N.i N.tZ X .Z) g' st'

end

public section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
theorem hi_eval [Kraken.Labels] {env : Env} {e hi : Sym} {x : Nat} (hx : e.eval env = BitVec.ofNat 64 x)
    (hlt : x < 2 ^ 32) (h : hi = hiIx e ∨ hi = .bin .shr .W32 e (.lit 16)) :
    hi.eval env = BitVec.ofNat 64 (x / 2 ^ 16) := by
  rcases h with rfl | rfl
  · exact hiIx_eval hx hlt
  · show BinOp.apply .shr .W32 (e.eval env) (BitVec.ofNat 64 16) = _
    rw [hx]
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, ext, low, shiftCount, shiftMask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

omit [Host] in
theorem wordS_eval [Kraken.Labels] {env : Env} {b x : Sym} {n : Nat} (hx : (x.eval env).toNat = n) :
    (wordS b x).eval env = b.eval env + BitVec.ofNat 64 (8 * n) := by
  have e : x.eval env = BitVec.ofNat 64 n := by rw [← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [wordS, Sym.eval, e, mul64', mul8_eq, add64]

/-- `gpow`'s length and buffer at a cut of a row. -/
theorem gpow_g (hJ : Start J) :
    startG J.y J.m0 44 = BitVec.ofNat 64 J.a.gpow.size ∧ J.a.gpow.size < 2 ^ 64 ∧
      ∃ gb, startG J.y J.m0 43 = gb ∧ BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 40) 8) = gb ∧
        KsAt J.m0.dmem gb J.a.gpow.toList ∧ ∀ i < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 i) := by
  obtain ⟨gb, h1, h2, h3, h4⟩ := gpow_reads hJ.pre
  have e2 := (UsizeAt.of_restrictTo h2).1
  have e1 := (UsizeAt.of_restrictTo h1).1
  have hb : BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 40) 8) = gb := by
    rw [wordOf_usizeAt e1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, e2.1, gb, hb, hb, h3, h4⟩
  show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 48) 8) = _
  rw [wordOf_usizeAt e2]

/-- **The known expressions' values.** -/
theorem known_eval (hJ : Start J) {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat}
    (hR : RowIn J j g st.data) {T : List (Nat × Val)} (hT : Vals J j T g) {r : List (Sym × Val)}
    (hr : ∀ p ∈ r, p.1.eval (A.envAt k g st.data) = J.val j p.2) :
    ∀ p ∈ known T r, p.1.eval (A.envAt k g st.data) = J.val j p.2 := by
  intro p hp
  simp only [known, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((hp | ⟨q, hq, rfl⟩) | rfl | rfl) | ⟨q, hq, rfl⟩
  · exact hr p hp
  · exact hT q hq
  · exact (hR.com.2.2 44 (by decide)).trans (gpow_g hJ).1
  · obtain ⟨gb, h1, h2, -⟩ := (gpow_g hJ).2.2
    exact (hR.com.2.2 43 (by decide)).trans (h1.trans h2.symm)
  · obtain ⟨hw, hrd⟩ := hR.stat q hq
    have hb := statL_base q hq
    show (A.envAt k g st.data).load q.1 q.2.1 q.2.2.1 = _
    rw [ProverAsm.Commit.X64.LeafHash.load_of_wordAt hb.2.2.1 (v := (J.val j q.2.2.2).toNat) (by
      rw [base_row hcA hb.2.1]
      exact wordAt_agree hw fun u hu => reads_same hJ.pre hJ.s8 hcA.k hA (hrd u hu)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A cut's only regions from 25 on. -/
theorem drop25 {B : Cut2} {l : List (Nat × Nat)} (h : B.rs.drop 25 = l) {g : Nat → BitVec 64} {r : Nat}
    (hr : 25 ≤ r) {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    ∃ q, l[r - 25]? = some q ∧ g q.1 = b ∧ q.2 = n := by
  rw [Cut.regions_get] at hb
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb
  refine ⟨q, ?_, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  rw [← h, List.getElem?_drop, show 25 + (r - 25) = r by omega]
  exact hq

/-- **A word of `gpow`**: its bytes at the start, bytes the claims read. -/
theorem gpow_at (hJ : Start J) {j i : Nat} (hlt : J.ix j i < J.a.gpow.size) :
    let a := startG J.y J.m0 43 + BitVec.ofNat 64 (8 * J.ix j i)
    NoWrap a 8 ∧ ∀ u < 8, Fr J (a + BitVec.ofNat 64 u) ∧
      J.m0.dmem.get? (a + BitVec.ofNat 64 u) = some (Sym.byteOf (J.val j (.gw i)) u) := by
  obtain ⟨-, -, gb, h1, -, hks, hrd⟩ := gpow_g hJ
  rw [h1]
  have hsz : 8 * J.a.gpow.toList.length = 8 * J.a.gpow.size := by simp
  have hnw : NoWrap gb (8 * J.a.gpow.size) := by have := hks.1; rwa [hsz] at this
  refine ⟨?_, fun u hu => ⟨fillReads_of_reads ?_, ?_⟩⟩
  · unfold NoWrap at hnw ⊢
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrd _ (by omega)
  · have hw := gpow_word hks hlt u (by rw [length_wordBytes8]; exact hu)
    rw [show off gb (8 * J.ix j i) = gb + BitVec.ofNat 64 (8 * J.ix j i) from rfl] at hw
    rw [hw]
    show _ = some (Sym.byteOf (kWord (J.gv j i)) u)
    rw [Job.gv, gAt_of_lt (J.a.ctx .keccak) hlt]
    exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

/-- **A word of `TABLES`' table `kk`** past a leaf that keeps the common facts: the buffer region 5's word at the cut
gives, the word mapped, a byte of `TABLES`' buffers. -/
theorem table_at (hJ : Start J) {A : Cut2} (hcA : RCut A) {g g' : Nat → BitVec 64} {st : MachineState}
    (hC : Common J g st.data)
    {d : MachineData} (hC' : Common J g' d) {kk : Nat} (hk : kk < 2) {n : Nat} (hn : n < 2 ^ 16) :
    let a := (A.envAt k g st.data).load 5 (24 * kk + 8) 8 + BitVec.ofNat 64 (8 * n)
    NoWrap a 8 ∧ Mapped d.dmem a 8 ∧ (∀ i < 8, InRegions J.tb (a + BitVec.ofNat 64 i)) ∧
      ∀ u < 8, d.dmem.get? (a + BitVec.ofNat 64 u) =
        some (Sym.byteOf (kWord (LeanVM.Parameters.g ^ (2 ^ (16 * kk) * n))) u) := by
  obtain ⟨buf, hu, hmap, hnw, hby, -, hin⟩ := tables_buf hJ.pre hJ.s8 hC'.1.1 hk
  have hu0 := t56_usize hJ.pre hJ.s8 hC'.com hC.com (by omega) hu
  have hl : (A.envAt k g st.data).load 5 (24 * kk + 8) 8 = buf :=
    tables_load hcA.k (hC.2.2 22 (by decide)) hu0 rfl
  rw [hl]
  have e : ∀ i, buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i = buf + BitVec.ofNat 64 (8 * n + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun u hu => ?_⟩
  · unfold NoWrap at hnw ⊢
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [e]; exact hmap _ (by omega)
  · rw [e]; exact hin _ (by omega)
  · have := hby n hn u (by rw [length_wordBytes8]; exact hu)
    rw [show off buf (8 * n) = buf + BitVec.ofNat 64 (8 * n) from rfl] at this
    rw [this]
    exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

/-- `TABLES`' tables have `2 ^ 16` words. -/
theorem table_len (hJ : Start J) {A : Cut2} (hcA : RCut A) {g : Nat → BitVec 64} {st : MachineState}
    (hC : Common J g st.data) {kk : Nat} (hk : kk < 2) :
    (A.envAt k g st.data).load 5 (24 * kk + 16) 8 = BitVec.ofNat 64 (2 ^ 16) := by
  obtain ⟨hmem, hb, -⟩ : FillTables .keccak J.y J.a J.tb J.m0.dmem := hJ.pre.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, h3 | ⟨-, hbs⟩⟩ := hmem
  · exact absurd (h3.2.symm.trans hb) (by decide)
  obtain ⟨buf, cap, -, -, hl, -⟩ := hbs kk hk
  have hl' : UsizeAt J.m0.dmem (off (addrOf gPowTablesLabel) (24 * kk + 16)) (BitVec.ofNat 64 (2 ^ 16)).toNat := hl
  have hu : UsizeAt st.data.dmem (off (addrOf gPowTablesLabel) (24 * kk + 16)) (BitVec.ofNat 64 (2 ^ 16)).toNat :=
    usizeAt_agree hl' fun i hi => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl (fillReads_of_T56 (inRange_off _ (by omega))))
  exact tables_load hcA.k (hC.2.2 22 (by decide)) hu rfl

omit [Host] in
/-- The test `x / 2^16 = 0` on the high half. -/
theorem hi0_eval [Kraken.Labels] {env : Env} {hi : Sym} {x : Nat} (hh : hi.eval env = BitVec.ofNat 64 (x / 2 ^ 16))
    (hlt : x < 2 ^ 32) (h : (SBool.cmp .eq .W32 hi (.lit 0)).eval env = true) : x < 2 ^ 16 := by
  simp only [SBool.eval, Sym.eval, hh, CmpOp.apply, low, Width.bits, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- **A leaf of a lookup's walk at a cut of the next lookup**, given that cut's regions from 25 on and its word. -/
theorem look_to (hJ : Start J) {A B : Cut2} (hcA : RCut A) (hcB : RCut B)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hR : RowIn J j g st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {K : List (Sym × Val)}
    (hK : ∀ p ∈ K, p.1.eval (A.envAt k g st.data) = J.val j p.2) (h : rowEdgeOk (kσ A B S) A B S = true)
    {T' : List (Nat × Val)} (hT : valsOk (kσ A B S) K T' = true)
    {X' : Nat → (Nat → BitVec 64) → MachineData → Prop} (hX : X' j (gOf (kσ A B S) (A.envAt k g st.data)) st'.data)
    {i' : Nat} {ph : Ph}
    (hnew : ∀ r, 25 ≤ r → ∀ b n, (B.regions (gOf (kσ A B S) (A.envAt k g st.data)))[r]? = some (b, n) → 0 < n ∧
      NoWrap b n ∧ Mapped st'.data.dmem b n ∧
      ∀ i < n, Fr J (b + BitVec.ofNat 64 i) ∨ InRegions J.tb (b + BitVec.ofNat 64 i))
    (hF : ph.F (J.val j (.gw i')) (gOf (kσ A B S) (A.envAt k g st.data)) st'.data) :
    At2 k J.m0 8 J.Out H0 B (LkAt J i' T' X' ph) (gOf (kσ A B S) (A.envAt k g st.data)) st' :=
  row_edge hJ hcA hcB hA hR hm hpc le_rfl h hnew ⟨j, (rowEdge (B := B) hJ hcA hA hR hm h).row, fun p hp =>
    hK (sv _ p.1, p.2) (List.contains_iff_mem.mp (List.all_eq_true.mp hT p hp)), hX, hF⟩

/-- **The word a lookup's cut holds**, as the code stores it. -/
theorem ph_eval {A : Cut2} {ph : Ph} {g : Nat → BitVec 64} {d : MachineData} {j i : Nat}
    (h25 : ph = .M ∨ ph = .N ∨ (∃ v, ph = .R v ∧ prodOk v = true) ∨
      ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8))) (hF : ph.F (J.val j (.gw i)) g d) :
    ∀ p ∈ ph.res (.gw i), p.1.eval (A.envAt k g d) = J.val j p.2 := by
  have load : Ld8 28 (J.val j (.gw i)) g d → A.rs[25]? = some (28, 8) →
      ∀ p ∈ [((Sym.load 25 0 8), Val.gw i)], p.1.eval (A.envAt k g d) = J.val j p.2 := fun hl h25 p hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact load8_of_bytes fun u hu => by rw [base_of h25, Nat.zero_add]; exact hl u hu
  rcases h25 with rfl | rfl | ⟨v, rfl, hv⟩ | ⟨hph, h25⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (redS_eval _ _ _).trans hF
  · exact fun p hp => absurd hp List.not_mem_nil
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hF
    exact (prod_eval hv h1 h2 h3 h4).trans h5
  · rcases hph with rfl | rfl
    · exact load hF h25
    · exact load hF h25

/-- **A lookup's step**: from the `i`-th `g_at`'s cut `A` at `ph` to a cut of the next lookup, given that the
walk passes `lkChk`, with `rx` more expressions whose values `X` gives, and that its leaves at the next lookup's cuts
turn the facts `X` into `X'`. -/
theorem look_step (hJ : Start J) {A : Cut2} {i : Nat}
    {T : List (Nat × Val)} {X X' : Nat → (Nat → BitVec 64) → MachineData → Prop} {ph : Ph} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A (LkAt J i T X ph) g st)
    (h25 : ph = .M ∨ ph = .N ∨ (∃ v, ph = .R v ∧ prodOk v = true) ∨
      ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8))) {lv : List Leaf}
    {e hi ln : Sym} {N : Nx} {rx : List (Sym × Val)} (hchk : lkChk A (known T (rx ++ ph.res (.gw i))) e hi ln N lv =
    true)
    (hrx : ∀ j, RowIn J j g st.data → X j g st.data → ∀ p ∈ rx, p.1.eval (A.envAt k g st.data) = J.val j p.2)
    (hX : ∀ j, RowIn J j g st.data → Vals J j T g → X j g st.data → (∀ p ∈ ph.res (.gw i),
      p.1.eval (A.envAt k g st.data) = J.val j p.2) → ∀ l ∈ lv, ∀ B ∈ [N.G, N.T, N.Z], l.stop = .at B.i → ∀ d,
      Match (A.envAt k g st.data) l.S d → X' j (gOf (kσ A B l.S) (A.envAt k g st.data)) d)
    (hwalk : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv → ∀ {R : MachineState → Prop},
      AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (J.tr shape) R st') lv →
      Eventually (J.tr shape) R st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧ AtNx J k N X' g' st') st := by
  obtain ⟨j, hR, hT, hx, hF⟩ := hA.p
  simp only [lkChk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcG⟩, hcT⟩, hcZ⟩, hrG⟩, hrZ⟩, hrT⟩, he⟩, hln⟩, hhi⟩, hall⟩ := hchk
  have hcA : RCut A := hcA
  have hcG : RCut N.G := hcG
  have hcT : RCut N.T := hcT
  have hcZ : RCut N.Z := hcZ
  have hres := ph_eval (k := k) h25 hF
  have hK := known_eval hJ hcA hA hR hT (r := rx ++ ph.res (.gw i)) fun p hp =>
    (List.mem_append.mp hp).elim (hrx j hR hx p) (hres p)
  have hev : e.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.ix j N.i) := hK _ he
  have hlnv : ln.eval (A.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hK _ hln
  have hlt := hR.lt N.i
  have hsz := (gpow_g hJ).2.1
  have hhv := hi_eval hev hlt hhi
  have hle : (leS ln e).eval (A.envAt k g st.data) = decide (J.a.gpow.size ≤ J.ix j N.i) :=
    leCond_eval hlnv hev hsz (by omega)
  have hgt : (gtS ln e).eval (A.envAt k g st.data) = decide (J.ix j N.i < J.a.gpow.size) :=
    gtCond_eval hlnv hev hsz (by omega)
  refine hwalk (allOf_of_forall fun l hl => ?_) (allOf_of_forall fun l hl st' ⟨hm, hc, hs⟩ => ?_)
  · have h := List.all_eq_true.mp hall l hl
    unfold lkLeaf at h
    split at h
    · rename_i r hr
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [hr, ← h.2]
      rfl
    · rename_i n hr
      rw [hr]
      trivial
    · cases h
  · have h := List.all_eq_true.mp hall l hl
    have hc : ∀ c ∈ l.conds, c.1.eval (A.envAt k g st.data) = c.2 := fun c hm => mem_of_allOf hc hm
    unfold lkLeaf at h
    split at h
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      have h1 := hc _ h.1
      rw [show onceS.eval (A.envAt k g st.data) = false from
        once_cut hJ.pre hJ.s8 hcA.k (hR.com.2.2 22 (by decide)) hR.com.com] at h1
      cases h1
    · rename_i n hr
      rw [hr] at hs
      have hpc : st'.pc = Host.addrOf (k + n) := hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, List.contains_iff_mem] at h
      rcases h with ((⟨-, hts⟩ | ⟨⟨⟨⟨rfl, hcd⟩, hed⟩, hv⟩, h28⟩) | ⟨⟨⟨⟨⟨rfl, hcd⟩, h16⟩, hed⟩, hv⟩, h28⟩) |
        ⟨⟨⟨⟨⟨rfl, hcd⟩, hed⟩, hv⟩, h28⟩, h29⟩
      · exfalso
        have l0 : (Sym.load 5 16 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 16) :=
          table_len hJ hcA hR.com (kk := 0) (by decide)
        have l1 : (Sym.load 5 40 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 16) :=
          table_len hJ hcA hR.com (kk := 1) (by decide)
        have hlo : (loIx e).eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.ix j N.i % 2 ^ 16) :=
          BitVec.eq_of_toNat_eq (by rw [loIx_eval hev, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (a := J.ix j N.i % 2 ^ 16) (by omega)])
        simp only [tblStop, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hts
        rcases hts with (⟨h0, h1⟩ | h1) | h1
        · have h16 := hi0_eval hhv hlt (hc _ h0)
          have := of_decide_eq_true ((leCond_eval l0 hev (by decide) (by omega)).symm.trans (hc _ h1))
          omega
        · have := of_decide_eq_true ((leCond_eval l0 hlo (by decide) (by omega)).symm.trans (hc _ h1))
          omega
        · have := of_decide_eq_true ((leCond_eval l1 hhv (by decide) (by omega)).symm.trans (hc _ h1))
          omega
      · -- `gpow[x]`'s load
        have hx' : J.ix j N.i < J.a.gpow.size := by
          rcases hcd with hcd | hcd
          · exact Nat.lt_of_not_le (of_decide_eq_false (hle.symm.trans (hc _ hcd)))
          · exact of_decide_eq_true (hgt.symm.trans (hc _ hcd))
        have hE := rowEdge (B := N.G) hJ hcA hA hR hm hed
        obtain ⟨hnw, hby⟩ := gpow_at hJ hx'
        have ea : gOf (kσ A N.G l.S) (A.envAt k g st.data) 28 =
            startG J.y J.m0 43 + BitVec.ofNat 64 (8 * J.ix j N.i) := by
          rw [gOf_of_sv h28, wordS_eval (by rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
          exact congrArg (· + _) (hR.com.2.2 43 (by decide))
        have hby' : ∀ u < 8, st'.data.dmem.get? (gOf (kσ A N.G l.S) (A.envAt k g st.data) 28 + BitVec.ofNat 64 u) =
            some (Sym.byteOf (J.val j (.gw N.i)) u) := fun u hu => by
          rw [ea, BlockMem.reads hJ.pre hJ.s8 hE.row.com.1.1 (.inl (hby u hu).1)]
          exact (hby u hu).2
        refine .done _ (⟨_, hE.keep 50 (by decide), .inl (look_to hJ hcA hcG hA hR hm hpc hK hed hv
          (hX j hR hT hx hres l hl N.G List.mem_cons_self hr _ hm) (fun r hr b n hb => ?_) hby')⟩)
        obtain ⟨q, hq, rfl, rfl⟩ := drop25 hrG hr hb
        obtain ⟨rfl, rfl⟩ : r = 25 ∧ q = (28, 8) := by
          rcases h0 : r - 25 with _ | m
          · rw [h0] at hq; exact ⟨by omega, (Option.some.inj hq).symm⟩
          · rw [h0] at hq; cases hq
        refine ⟨by decide, by rw [ea]; exact hnw, fun u hu => by rw [hby' u hu]; rfl, fun u hu => .inl ?_⟩
        rw [ea]
        exact (hby u hu).1
      · -- `TABLES.0[x]`'s load
        have hx' : J.a.gpow.size ≤ J.ix j N.i := by
          rcases hcd with hcd | hcd
          · exact of_decide_eq_true (hle.symm.trans (hc _ hcd))
          · exact Nat.le_of_not_lt (of_decide_eq_false (hgt.symm.trans (hc _ hcd)))
        have h16' := hi0_eval hhv hlt (hc _ h16)
        have hE := rowEdge (B := N.Z) hJ hcA hA hR hm hed
        obtain ⟨hnw, hmp, hin, hby⟩ := table_at hJ hcA hR.com hE.row.com (kk := 0) (by decide) h16'
        have ea : gOf (kσ A N.Z l.S) (A.envAt k g st.data) 28 =
            (A.envAt k g st.data).load 5 (24 * 0 + 8) 8 + BitVec.ofNat 64 (8 * J.ix j N.i) := by
          rw [gOf_of_sv h28, wordS_eval (by rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
          rfl
        refine .done _ (⟨_, hE.keep 50 (by decide), .inr (.inr (look_to hJ hcA hcZ hA hR hm hpc hK hed hv
          (hX j hR hT hx hres l hl N.Z
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr _ hm) (fun r hr b n hb => ?_) fun u
                hu => ?_))⟩)
        · obtain ⟨q, hq, rfl, rfl⟩ := drop25 hrZ hr hb
          obtain ⟨rfl, rfl⟩ : r = 25 ∧ q = (28, 8) := by
            rcases h0 : r - 25 with _ | m
            · rw [h0] at hq; exact ⟨by omega, (Option.some.inj hq).symm⟩
            · rw [h0] at hq; cases hq
          dsimp only
          rw [ea]
          exact ⟨by decide, hnw, hmp, fun u hu => .inr (hin u hu)⟩
        · rw [ea, hby u hu]
          show _ = some (Sym.byteOf (kWord (J.gv j N.i)) u)
          rw [Job.gv, gAt_of_le (J.a.ctx .keccak) hx', Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      · -- both tables' loads
        have hx' : J.a.gpow.size ≤ J.ix j N.i := by
          rcases hcd with hcd | hcd
          · exact of_decide_eq_true (hle.symm.trans (hc _ hcd))
          · exact Nat.le_of_not_lt (of_decide_eq_false (hgt.symm.trans (hc _ hcd)))
        have hE := rowEdge (B := N.T) hJ hcA hA hR hm hed
        obtain ⟨hnw, hmp, hin, hby⟩ := table_at hJ hcA hR.com hE.row.com (kk := 0) (by decide)
          (Nat.mod_lt (J.ix j N.i) (by decide : 0 < 2 ^ 16))
        obtain ⟨hnw1, hmp1, hin1, hby1⟩ := table_at hJ hcA hR.com hE.row.com (kk := 1) (by decide)
          (show J.ix j N.i / 2 ^ 16 < 2 ^ 16 by omega)
        have ea : gOf (kσ A N.T l.S) (A.envAt k g st.data) 28 =
            (A.envAt k g st.data).load 5 (24 * 0 + 8) 8 + BitVec.ofNat 64 (8 * (J.ix j N.i % 2 ^ 16)) := by
          rw [gOf_of_sv h28, wordS_eval (loIx_eval hev)]
          rfl
        have eb : gOf (kσ A N.T l.S) (A.envAt k g st.data) 29 =
            (A.envAt k g st.data).load 5 (24 * 1 + 8) 8 + BitVec.ofNat 64 (8 * (J.ix j N.i / 2 ^ 16)) := by
          rw [gOf_of_sv h29, wordS_eval (by rw [hhv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
          rfl
        refine .done _ (⟨_, hE.keep 50 (by decide), .inr (.inl (look_to hJ hcA hcT hA hR hm hpc hK hed hv
          (hX j hR hT hx hres l hl N.T (List.mem_cons_of_mem _ List.mem_cons_self) hr _ hm)
              (fun r hr b n hb => ?_)
          ⟨_, _, fun u hu => by rw [ea]; exact hby u hu, fun u hu => by rw [eb]; exact hby1 u hu, ?_⟩))⟩)
        · obtain ⟨q, hq, rfl, rfl⟩ := drop25 hrT hr hb
          rcases h0 : r - 25 with _ | _ | m
          · rw [h0] at hq
            obtain rfl := (Option.some.inj hq).symm
            dsimp only
            rw [ea]
            exact ⟨by decide, hnw, hmp, fun u hu => .inr (hin u hu)⟩
          · rw [h0] at hq
            obtain rfl := (Option.some.inj hq).symm
            dsimp only
            rw [eb]
            exact ⟨by decide, hnw1, hmp1, fun u hu => .inr (hin1 u hu)⟩
          · rw [h0] at hq; cases hq
        · show _ = kWord (J.gv j N.i)
          rw [Job.gv, gAt_of_le (J.a.ctx .keccak) hx', kWord_gPow_split (J.ix j N.i)]
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    · cases h

end

end ProverAsm.Layout.FillJob.Keccak
