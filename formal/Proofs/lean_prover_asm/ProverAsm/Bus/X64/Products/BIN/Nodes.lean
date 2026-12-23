module

public import ProverAsm.Bus.X64.Products.BIN.Lambda

/-!
# `gkr::prove_products_with`: the binary layer's nodes

After the combiner, per tree `t` the code reads the layer below's `Vec` (`ptr_t + 24 (D - 1)`, own
region `1 + t`): its first node (own region 4) and, when it stores two, its second (own region 5), else
`F192::ONE` (`BIN.nodeC t two`). The level below is even (`D` odd), so stored (`LayersOf`), and its
two nodes are `kid a t 0`, `kid a t 1` (the identity past what it stores).

- `NodesAt`: tree `t`'s nodes in memory, at ghosts `132 + 2t` and `133 + 2t`;
- `KidLanes`: tree `u`'s nodes' limbs in ghosts `160 + 6u` on (the pushes' scalars);
- `to_node`: a leaf at tree `t`'s nodes' cut, the nodes new regions in the layer's block;
- `lb_node`, `node_next`: the edges `lb → t0`, `t0 → t1` and `t1 → t2`, each tree's level storing two
  nodes or one (`t0_t1` an instance).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Bus.X64.Coarsen (load_usize)
open ProverAsm.Bus.X64.LayoutTables (load_limb)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **Tree `t`'s nodes** of the level below in memory: the first at ghost `132 + 2t`; the second at
`133 + 2t` when the level stores two, else the identity. -/
def NodesAt (a : ProductsArgs) (t : Fin 3) (two : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  EsAt d.dmem (g (132 + 2 * t.val)) [kid a t 0] ∧
    if two then EsAt d.dmem (g (133 + 2 * t.val)) [kid a t 1] else kid a t 1 = 1

/-- **Tree `u`'s nodes' limbs**: the first's in ghosts `160 + 6u` on, the second's in `163 + 6u` on. -/
def KidLanes (a : ProductsArgs) (u : Fin 3) (g : Nat → BitVec 64) : Prop :=
  XLanes (kid a u 0) (160 + 6 * u.val) g ∧ XLanes (kid a u 1) (163 + 6 * u.val) g

/-- **At tree `t`'s nodes' cut**: `PLb`, the nodes (`NodesAt`), ghost 155 `D - 1`, the earlier trees'
nodes' limbs. -/
def PNd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (t : Fin 3) (two : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLb rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d ∧ NodesAt a t two g d ∧
    ((g 155).toNat = a.D - 1 ∧ ∀ u : Fin 3, u.val < t.val → KidLanes a u g)

/-- Each scalar 24 bytes: byte `24 i + j` of the list's is byte `j` of its `i`th. -/
theorem flatMap_get : ∀ (xs : List E) {i j : Nat} (hi : i < xs.length) (hj : j < 24),
    (xs.flatMap E.toBytes)[24 * i + j]'(by rw [esBytes_length]; omega) =
      xs[i].toBytes[j]'(by rw [LayoutTables.E_toBytes_length]; exact hj)
  | [], _, _, hi, _ => absurd hi (by simp)
  | x :: xs, 0, j, _, hj => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left]
  | x :: xs, i + 1, j, hi, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [LayoutTables.E_toBytes_length]; omega)]
    simp only [LayoutTables.E_toBytes_length]
    rw [← flatMap_get xs (by simp at hi; omega) hj]
    congr 1
    omega

/-- **The `i`th scalar** of a list in memory. -/
theorem esAt_get {d : DataMem} {p : BitVec 64} {xs : List E} (h : EsAt d p xs) {i : Nat} (hi : i < xs.length) :
    EsAt d (p + BitVec.ofNat 64 (24 * i)) [xs[i]] := by
  have hnw := h.1
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; simp; omega, fun j hj => ?_⟩
  have hj' : j < 24 := by simpa [LayoutTables.flatMap_one, LayoutTables.E_toBytes_length] using hj
  simp only [LayoutTables.flatMap_one]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.2 (24 * i + j) (by rw [esBytes_length]; omega), flatMap_get xs hi hj']

/-- **The shape of a nodes' cut**: the `ProverState` and the layer below's headers its own regions 0
to 3, the first node 4, the second 5 when stored; read-only from 26 on; the headers' aliases. -/
structure NodeShape (t : Fin 3) (two : Bool) (B : Cut2) : Prop where
  std : Std B
  ps : B.rs[own 0]? = some (3, 288)
  hdr : ∀ u : Fin 3, B.rs[own (1 + u.val)]? = some (129 + u.val, 24)
  left : B.rs[own 4]? = some (132 + 2 * t.val, 24)
  right : two = true → B.rs[own 5]? = some (133 + 2 * t.val, 24)
  length : B.rs.length = if two then 31 else 30
  born : ∀ r ∈ B.born, r = 8 ∨ r = 9 ∨ 24 ≤ r
  bornL : own 4 ∈ B.born
  bornR : two = true → own 5 ∈ B.born
  ro : ∀ r, r < B.rs.length → 26 ≤ r → r ∈ B.ro
  ps_ro : own 0 ∉ B.ro
  aliases : B.aliases.tail = BIN.hdA
  bounds : B.bounds.drop 17 = []
  dirty : B.dirty.tail = [(24, 0, 1)]
  task : ∀ g, (B.regions g)[24]? = some (g taskG, 1)

theorem nodeShape [Kraken.Labels] (t : Fin 3) (two : Bool) : NodeShape t two (BIN.nodeC t.val two) := by
  fin_cases t <;> cases two <;>
    exact ⟨cut2_std, rfl, fun u => by fin_cases u <;> rfl, rfl, fun h => by revert h; decide, rfl,
      by decide, by decide, fun h => by revert h; decide, by decide, by decide, rfl, List.drop_eq_nil_of_le (by simp [BIN.nodeC, BIN.t0, BIN.t0One, BIN.t1, BIN.t1One, BIN.t2,
        BIN.t2One, BIN.nodes, BIN.nodes1, BIN.cutB, cut3, cut2, alignB, constAl, consts_length]), rfl,
      cut3_task⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- The ghosts an edge into a nodes' cut sets: the nodes' (132 to 137), 155, the lanes (160 to 177). -/
def NodeKeys (τ : List (Nat × Sym)) : Bool :=
  τ.all fun q => decide (132 ≤ q.1 ∧ q.1 ≤ 137) || q.1 == 155 || decide (160 ≤ q.1 ∧ q.1 ≤ 177)

omit [Host] in
theorem nodeKeys_keep [Kraken.Labels] {τ : List (Nat × Sym)} (h : NodeKeys τ = true) {env : Env} {j : Nat}
    (hj : j < 132 ∨ (137 < j ∧ j < 155) ∨ (155 < j ∧ j < 160) ∨ 177 < j) : gOf τ env j = env.vars j :=
  BL.gOf_out (fun q hq => by
    have := List.all_eq_true.mp h q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    omega) env

/-- **A leaf at tree `t`'s nodes' cut** (`BIN.nodeC t two`) from a standard cut `A` with `PLb` (the
`ProverState` and the layer below's headers its own regions 0 to 3), its writes the stack: the
layer below's length (`hlen`) two or one, its pointer the first node's (own region 4) and 24 more the
second's (own region 5), in the layer's block; `PLb` kept, `NodesAt`, and the ghost facts `Q'`. -/
theorem to_node (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A)
    (hAh : ∀ u : Fin 3, A.rs[own (1 + u.val)]? = some (129 + u.val, 24)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r)
    (t : Fin 3) (two : Bool) {sp : Sponge} {bytes : List UInt8} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hpb : PLb rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g st.data)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (BIN.nodeC t.val two).i)) {τ : List (Nat × Sym)}
    (hok : edgeOk2 τ A (BIN.nodeC t.val two) 29 Sy stk = true) (hkeys : KeepsBase τ = true)
    (hτ : NodeKeys τ = true) (h132 : sv τ (132 + 2 * t.val) = .load (own (1 + t.val)) 8 8)
    (h133 : two = true → sv τ (133 + 2 * t.val) = .bin .add .W64 (.load (own (1 + t.val)) 8 8) (.lit 24))
    (hlen : (A.envAt k g st.data).load (own (1 + t.val)) 16 8 = if two then 2#64 else 1#64)
    {Q' : (Nat → BitVec 64) → Prop} (hQ' : Q' (gOf τ (A.envAt k g st.data))) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.nodeC t.val two)
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d ∧ NodesAt a t two g d ∧ Q' g)
      (gOf τ (A.envAt k g st.data)) st' := by
  have hB := nodeShape t two
  have hb := hA.p.1
  have hfx := hA.fixed
  have hg : ∀ j, (j < 132 ∨ (137 < j ∧ j < 155) ∨ (155 < j ∧ j < 160) ∨ 177 < j) → (gOf τ (A.envAt k g st.data)) j = g j :=
    fun j hj => nodeKeys_keep hτ hj
  have hgg : ∀ j, BaseG j → (gOf τ (A.envAt k g st.data)) j = g j := fun j hj => gOf_base hkeys hj
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim (A.envAt k g st.data) stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  obtain ⟨hpr, ⟨hD152, h150, h154⟩, hodd, hhdr⟩ := hpb
  have hD64 := hpr.D64
  /- the layer below of tree `t`: stored, its header the region `1 + t` -/
  have hreg : (A.envAt k g st.data).regions[own (1 + t.val)]? = some (g (129 + t.val), 24) := regions_some (hAh t)
  obtain ⟨σ, -, -, -, -, -, hly, -⟩ := hpr.rt
  obtain ⟨ls, hla, hof⟩ := hly t
  have hlsl := hof.1
  obtain ⟨cap, q, hc0, hc8, hc16, hle, hes, hblk⟩ := hla.2.2.2.2 (a.D - 1) (by omega)
  rw [← (hhdr t).2] at hc0 hc8 hc16
  set l := ls[a.D - 1].toList with hl
  have hst := hof.2 (a.D - 1) (by omega) (.inl (by omega))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hst
  have hsz := kids_size a t ((hpre.2.2.2.2.2.1 t).2.1) (by omega)
  have hnwq := hes.1
  unfold NoWrap at hnwq
  have hq8 : (A.envAt k g st.data).load (own (1 + t.val)) 8 8 = q := by
    rw [load_usize hreg (by rw [← off]; exact hc8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlenN : l.length = if two then 2 else 1 := by
    have h16 := load_usize hreg (by rw [← off]; exact hc16)
    rw [hlen] at h16
    have := congrArg BitVec.toNat h16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    cases two <;> simpa using this.symm
  have hl0 : 0 < l.length := by cases two <;> simp [hlenN]
  have hkid : ∀ i < 2, kid a t i = l.getD i 1 := fun i hi => by
    rw [kid]
    exact hst.2.2 i (by rw [hsz]; exact hi)
  /- the block: the call's, or a `Leaves`' -/
  have hcap : 0 < cap := by omega
  have hy : ∀ i < 24 * l.length, RtMem σ0 T sc.lines m0.dmem (q + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (q + BitVec.ofNat 64 i) := by
    intro i hi
    rcases hblk with h0 | ⟨-, hn | ht⟩
    · omega
    · exact (hn.2.2 i (by omega)).1.imp_right taken_freed
    · exact .inr (taken_freed ⟨_, ht, inRange_add_self (by omega)⟩)
  have hes0 : EsAt st.data.dmem q [kid a t 0] := by
    have := esAt_get hes (i := 0) hl0
    rw [Nat.mul_zero, BitVec.add_zero] at this
    rw [hkid 0 (by decide), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl0, Option.getD_some]
    exact this
  have hesR : two = true → EsAt st.data.dmem (q + 24#64) [kid a t 1] := fun h2 => by
    have hl1 : 1 < l.length := by rw [hlenN, h2]; decide
    have := esAt_get hes hl1
    rw [hkid 1 (by decide), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1, Option.getD_some]
    exact this
  have h132' : (gOf τ (A.envAt k g st.data)) (132 + 2 * t.val) = q := by
    show (sv τ _).eval (A.envAt k g st.data) = _
    rw [h132]
    exact hq8
  have h133' : two = true → (gOf τ (A.envAt k g st.data)) (133 + 2 * t.val) = q + 24#64 := fun h2 => by
    show (sv τ _).eval (A.envAt k g st.data) = _
    rw [h133 h2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (A.envAt k g st.data).load (own (1 + t.val)) 8 8 = q from hq8]
  /- the nodes off the stack -/
  have hnotS : ∀ i < 24 * l.length, ¬InLim (A.envAt k g st.data) stk (q + BitVec.ofNat 64 i) := fun i hi h =>
    rtMemT_not_stack hpre (hy i hi) (hR _ h)
  have hb' : Base m0 (gOf τ (A.envAt k g st.data)) st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨u, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases u <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk hR
  have hhdr' : HdrG a (gOf τ (A.envAt k g st.data)) := fun u => by
    rw [hg _ (.inl (by omega)), hg _ (.inl (by omega)), hg 154 (by decide)]
    exact hhdr u
  /- the new regions -/
  have hown : ∀ (o : Nat), (o = 0 ∨ two = true ∧ o = 24) → ∀ r, r ∈ (BIN.nodeC t.val two).ro →
      r ∈ (BIN.nodeC t.val two).born →
      Mapped st'.data.dmem (q + BitVec.ofNat 64 o) 24 ∧ NoWrap (q + BitVec.ofNat 64 o) 24 ∧
      (∀ r2 b2 n2, r2 ≠ r → ((BIN.nodeC t.val two).regions (gOf τ (A.envAt k g st.data)))[r2]? = some (b2, n2) →
        (r ∉ (BIN.nodeC t.val two).ro ∨ r2 ∉ (BIN.nodeC t.val two).ro) → Apart (q + BitVec.ofNat 64 o) 24 b2 n2) ∧
      (r ∉ (BIN.nodeC t.val two).born → ∀ i < 24, ¬Out σ0 S m0 T sc a (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      (r ∈ (BIN.nodeC t.val two).born → ∀ i < 24, Out σ0 S m0 T sc a (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = none) := by
    intro o ho r hro hrb
    have hol : o + 24 ≤ 24 * l.length := by
      rcases ho with rfl | ⟨h2, rfl⟩
      · omega
      · rw [hlenN, h2]; decide
    refine fresh_born hpre hS hAs hB.std hAb hA hgg hb' (hB.task _) (by rw [hg taskG (by decide)]; exact hpr.task)
      hrb (by decide) (fun i hi => hk _ (by rw [addr_add, hes.2 (o + i) (by rw [esBytes_length]; omega)]; rfl))
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (fun i hi => by
        rw [addr_add]
        rcases hy (o + i) (by omega) with (h | h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (line_blocks h)))
        · exact .inr (.inr (.inl h)))
      fun r2 b2 n2 hne h24 hro2 hrb2 => ?_
    have hl2 := regions_lt (B := BIN.nodeC t.val two) hrb2
    rw [hB.length] at hl2
    rcases (show r2 = own 0 ∨ 26 ≤ r2 by unfold own; omega) with rfl | h26
    · rw [regions_some hB.ps] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      rw [hg 3 (by decide), h3]
      refine LayoutTables.apart_of_sep (Q := fun y => RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y)
        (by decide) (by decide) (fun i hi => by rw [addr_add]; exact hy (o + i) (by omega)) fun i hi hq => ?_
      rcases hq with hq | hq
      · exact regions_not_rtMem hpre ⟨_, hps, inRange_add_self hi⟩ hq
      · exact (ps_apart hpre).2 i hi hq
    · exfalso
      rcases hro2 with h | h
      · exact h hro
      · exact h (hB.ro r2 (by rw [hB.length]; exact hl2) h26)
  refine pstep hpre hS hAs hB.std hA hm hpc hok hkeys (fun q' hq' => ?_) ?_ ?_ ?_
    ⟨⟨hpr', ⟨by rw [hg 152 (by decide)]; exact hD152, by rw [hg 150 (by decide)]; exact h150,
      by rw [hg 154 (by decide), hg 152 (by decide)]; exact h154⟩, hodd, hhdr'⟩, ⟨?_, ?_⟩, hQ'⟩
  · -- the writes: the stack, `IN_TASK`'s byte
    simp only [hAd, stk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hB.task _)
        (List.mem_of_mem_tail (by rw [hB.dirty]; exact List.mem_singleton_self _)) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
  · -- the new regions: the nodes, in the layer's block, born
    intro r hr b n hrb
    have hl2 := regions_lt (B := BIN.nodeC t.val two) hrb
    rw [hB.length] at hl2
    have hr' : r = own 4 ∨ (two = true ∧ r = own 5) := by
      unfold own
      cases two
      · exact .inl (by simp at hl2; omega)
      · simp at hl2 ⊢; omega
    rcases hr' with rfl | ⟨h2, rfl⟩
    · rw [regions_some hB.left] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h132', ← BitVec.add_zero q, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact hown 0 (.inl rfl) _ (hB.ro _ (by rw [hB.length]; cases two <;> decide) (by decide)) hB.bornL
    · rw [regions_some (hB.right h2)] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h133' h2, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
      exact hown 24 (.inr ⟨h2, rfl⟩) _ (hB.ro _ (by rw [hB.length, h2]; decide) (by decide)) (hB.bornR h2)
  · -- the aliases: `ps`, and `below u` 16 bytes into its header
    intro q' hq'
    rw [hB.aliases] at hq'
    simp only [BIN.hdA, psA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    have hal : ∀ u : Fin 3, (BIN.below u.val).eval ((BIN.nodeC t.val two).envAt k (gOf τ (A.envAt k g st.data)) st'.data) =
        ((BIN.nodeC t.val two).envAt k (gOf τ (A.envAt k g st.data)) st'.data).base (own (1 + u.val)) + BitVec.ofInt 64 16 := by
      intro u
      rw [Env.base_eq (show ((BIN.nodeC t.val two).envAt k (gOf τ (A.envAt k g st.data)) st'.data).regions[own (1 + u.val)]? = _ from
        regions_some (hB.hdr u)), show BitVec.ofInt 64 16 = 16#64 from rfl, (hhdr' u).1, below_eval]
      rfl
    rcases hq' with rfl | rfl | rfl | rfl
    · show (gOf τ (A.envAt k g st.data)) 3 = _
      rw [Env.base_eq (show ((BIN.nodeC t.val two).envAt k (gOf τ (A.envAt k g st.data)) st'.data).regions[own 0]? = _ from regions_some hB.ps),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact hal 0
    · exact hal 1
    · exact hal 2
  · intro q' hq'
    rw [hB.bounds] at hq'
    cases hq'
  · -- the first node
    rw [h132']
    exact EsAt.keep hes0 hso fun i hi => hnotS i (by
      have := hl0
      have h24 : i < 24 := by simpa using hi
      omega)
  · -- the second, or the identity
    cases two with
    | true =>
      simp only [↓reduceIte]
      rw [h133' rfl]
      refine EsAt.keep (hesR rfl) hso fun i hi => ?_
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add]
      exact hnotS (24 + i) (by rw [hlenN]; simp at hi ⊢; omega)
    | false =>
      show kid a t 1 = 1
      rw [hkid 1 (by decide), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlenN]; rfl)]
      rfl

omit [Host] in
/-- The identity's limbs: `1`, `0`, `0`. -/
theorem one_limb (j : Fin 3) : ((1 : E).limb j).lane.toBitVec = BitVec.ofNat 64 (if j.val = 0 then 1 else 0) := by
  fin_cases j <;> rfl

omit [Host] in
/-- `x - 1` as `x + (2^64 - 1)`, the code's decrement, for a positive `x`. -/
theorem toNat_add_m1 {x : BitVec 64} (h : 0 < x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  rw [show x + 18446744073709551615#64 = x - BitVec.ofNat 64 1 by rw [BitVec.sub_eq_add_neg]; rfl]
  exact ProverAsm.Commit.X64.toNat_sub_ofNat h

/-- **`lb →` tree 0's nodes**: the layer below's length (`hlen`) two or one; `PNd` at tree 0, ghost
155 `D - 1`. -/
theorem lb_node (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S) (two : Bool)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.lb
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d) g st)
    (hm : Match (BIN.lb.envAt k g st.data) (if two then BIN.wkLb.S3 else BIN.wkLb.S2) st'.data)
    (hpc : st'.pc = Host.addrOf (k + (BIN.nodeC 0 two).i))
    (hlen : (BIN.lb.envAt k g st.data).load (own 1) 16 8 = if two then 2#64 else 1#64) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.nodeC 0 two)
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes 0 two g d)
      (gOf (srcσ (if two then BIN.wkLb.S3 else BIN.wkLb.S2) BIN.σLbT0) (BIN.lb.envAt k g st.data)) st' := by
  have hbg := hA.p.2.2.1
  have h155 : ∀ τ : List (Nat × Sym), sv τ 155 = .bin .add .W64 (.var 152) (.lit 18446744073709551615) →
      (gOf τ (BIN.lb.envAt k g st.data) 155).toNat = a.D - 1 := fun τ h => by
    show ((sv τ 155).eval _).toNat = _
    rw [h]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (g 152 + 18446744073709551615#64).toNat = _
    rw [toNat_add_m1 (by rw [hbg.1]; have := hA.p.2.2.2.1; omega), hbg.1]
  have hhdr : ∀ u : Fin 3, BIN.lb.rs[own (1 + u.val)]? = some (129 + u.val, 24) := fun u => by fin_cases u <;> rfl
  cases two with
  | true =>
    have hok := BIN.okLbT0
    simp only [↓reduceIte] at hm hlen ⊢
    rw [BIN.srcNodes.1] at hok ⊢
    exact to_node (t := 0) (two := true) hpre hS cut2_std hhdr rfl cut3_task (by decide) hA hA.p.2 hm hpc hok
      (by decide) (by decide) rfl (fun _ => rfl) hlen (Q' := fun g => (g 155).toNat = a.D - 1 ∧
        ∀ u : Fin 3, u.val < 0 → KidLanes a u g) ⟨h155 _ rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | false =>
    have hok := BIN.okLbT0One
    simp only [Bool.false_eq_true, ↓reduceIte] at hm hlen ⊢
    rw [BIN.srcNodes.2.1] at hok ⊢
    exact to_node (t := 0) (two := false) hpre hS cut2_std hhdr rfl cut3_task (by decide) hA hA.p.2 hm hpc hok
      (by decide) (by decide) rfl nofun hlen (Q' := fun g => (g 155).toNat = a.D - 1 ∧
        ∀ u : Fin 3, u.val < 0 → KidLanes a u g) ⟨h155 _ rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **A nodes' cut to the next tree's** (`t → t'`, `t' = t + 1`): the source's nodes' limbs loaded at
the edge (`hL`, `hR`: the second's, or the identity's literals) give `KidLanes a t`; the earlier
trees' kept (`hlo`), ghost 155 kept. -/
theorem node_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) (two : Bool) (t' : Fin 3) (ht : t'.val = t.val + 1) (two' : Bool)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.nodeC t.val two)
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes t two g d) g st)
    {Sy : SState} (hm : Match ((BIN.nodeC t.val two).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (BIN.nodeC t'.val two').i)) {τ : List (Nat × Sym)}
    (hok : edgeOk2 τ (BIN.nodeC t.val two) (BIN.nodeC t'.val two') 29 Sy stk = true) (hkeys : KeepsBase τ = true)
    (hτ : NodeKeys τ = true) (h132 : sv τ (132 + 2 * t'.val) = .load (own (1 + t'.val)) 8 8)
    (h133 : two' = true → sv τ (133 + 2 * t'.val) = .bin .add .W64 (.load (own (1 + t'.val)) 8 8) (.lit 24))
    (hlen : ((BIN.nodeC t.val two).envAt k g st.data).load (own (1 + t'.val)) 16 8 = if two' then 2#64 else 1#64)
    (h155 : ∀ q ∈ τ, q.1 ≠ 155) (hlo : ∀ q ∈ τ, q.1 < 160 ∨ 160 + 6 * t.val ≤ q.1)
    (hL : ∀ j : Fin 3, sv τ (160 + 6 * t.val + j.val) = .load (own 4) (8 * j.val) 8)
    (hR : ∀ j : Fin 3, sv τ (163 + 6 * t.val + j.val) =
      if two then .load (own 5) (8 * j.val) 8 else .lit (if j.val = 0 then 1 else 0)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.nodeC t'.val two')
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes t' two' g d)
      (gOf τ ((BIN.nodeC t.val two).envAt k g st.data)) st' := by
  have hB := nodeShape t two
  obtain ⟨hpb, ⟨hn0, hn1⟩, h155g, hkl⟩ := hA.p.2
  have hout : ∀ j, (∀ q ∈ τ, q.1 ≠ j) → gOf τ ((BIN.nodeC t.val two).envAt k g st.data) j = g j := fun j h => BL.gOf_out h ((BIN.nodeC t.val two).envAt k g st.data)
  have hlanes : KidLanes a t (gOf τ ((BIN.nodeC t.val two).envAt k g st.data)) := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show (sv τ _).eval ((BIN.nodeC t.val two).envAt k g st.data) = _
      rw [hL j]
      exact load_limb (Env.base_eq (regions_some hB.left)) hn0 j
    · show (sv τ _).eval ((BIN.nodeC t.val two).envAt k g st.data) = _
      rw [hR j]
      cases two with
      | true =>
        simp only [↓reduceIte] at hn1
        exact load_limb (Env.base_eq (regions_some (hB.right rfl))) hn1 j
      | false =>
        rw [show kid a t 1 = 1 from hn1, one_limb]
        rfl
  refine to_node hpre hS hB.std hB.hdr hB.dirty hB.task hB.born t' two' hA hpb hm hpc hok hkeys hτ h132
    h133 hlen (Q' := fun g => (g 155).toNat = a.D - 1 ∧ ∀ u : Fin 3, u.val < t'.val → KidLanes a u g)
    ⟨by rw [hout 155 h155]; exact h155g, fun u hu => ?_⟩
  rcases (show u.val < t.val ∨ u = t from (Nat.lt_or_eq_of_le (by omega)).imp_right Fin.ext) with hu | rfl
  · obtain ⟨h0, h1⟩ := hkl u hu
    have hk : ∀ j : Nat, 160 + 6 * u.val ≤ j → j < 160 + 6 * t.val → gOf τ ((BIN.nodeC t.val two).envAt k g st.data) j = g j := fun j h1 h2 =>
      hout j fun q hq he => by have := hlo q hq; omega
    exact ⟨fun j => by rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h0 j,
      fun j => by rw [hk _ (by omega) (by have := j.isLt; omega)]; exact h1 j⟩
  · exact hlanes

/-- **`t0 → t1`**, both levels storing two nodes: `node_next` on the checked edge (`okT0T1`, `srcNodes`);
the other seven edges between nodes' cuts are its like. -/
theorem t0_t1 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.t0
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes 0 true g d) g st)
    (hm : Match (BIN.t0.envAt k g st.data) BIN.wkT0.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.t1.i))
    (hlen : (BIN.t0.envAt k g st.data).load (own 2) 16 8 = 2#64) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.t1
      (fun g d => Base m0 g d ∧ PNd rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes 1 true g d)
      (gOf (srcσ BIN.wkT0.S3 BIN.σT0T1) (BIN.t0.envAt k g st.data)) st' := by
  have hok := BIN.okT0T1
  rw [BIN.srcNodes.2.2.1] at hok ⊢
  exact node_next (t := 0) (two := true) (t' := 1) (two' := true) hpre hS rfl hA hm hpc hok (by decide) (by decide)
    rfl (fun _ => rfl) hlen (by decide) (by decide) (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)

end

end

end ProverAsm.Bus.X64.Products.R
