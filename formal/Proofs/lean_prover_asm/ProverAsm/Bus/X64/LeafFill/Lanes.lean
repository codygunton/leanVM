module

public import ProverAsm.Bus.X64.LeafFill.Sums
public import ProverAsm.Commit.X64.Twiddle

/-!
# `LeafBlock::fill`: the facts of the lanes' loop

- `LG`: what each turn keeps, `s` turns done; `LG.move` across a step that writes the frame only.
- `SumG`: the unreduced sums of the first `j` terms on the four lanes; `TG`: the registers over the terms; `CoG`, `VlG`: the term's
  coefficient and its source's values.
- `col_word`: a column's word; `col_kinds`: the regions of a column's entry and of its four words.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)
open ProverAsm.Bus.X64.LayoutTables (bytes_of_usizeAt)

set_option Elab.async false

@[expose] public section

/-- **What the lanes' loop keeps**, `s` turns done. -/
structure LG (x : Ctx) (bf : Option (BitVec 64)) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = BitVec.ofNat 64 x.z0
  g8 : g 8 = reg x.m0 .r8
  g9 : g 9 = BitVec.ofNat 64 x.cols.length
  g30 : g 30 = BitVec.ofNat 64 x.n
  tm : TmG x g
  kg : KG x g
  buf : BufG x bf g
  coef : Coef x d.dmem (g 38) x.T
  inp : ∀ a, x.inputs a → d.dmem.get? a = x.m0.dmem.get? a
  g45 : g 45 = x.op + BitVec.ofNat 64 (96 * (x.n / 4))
  g48 : g 48 = BitVec.ofNat 64 (if x.lb.onto then 1 else 0)
  g70 : g 70 = gWord 4
  g46 : g 46 = x.op + BitVec.ofNat 64 (96 * s)
  g47 : g 47 = BitVec.ofNat 64 s
  pw : ∀ l < 4, g (74 + l) = gWord (x.z0 + 4 * s + l)
  lt : s < x.n / 4
  sl : SlotsAt d.dmem x.op (x.lanesA s).1

/-- **The sums of the first `j` terms**, unreduced. -/
def SumG (x : Ctx) (s j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ l < 4, ∀ c < 3, red (g (acL c l)) (g (acL c l + 1)) = lm (x.psum (x.z0 + 4 * s + l) j) c

/-- The registers over the terms, `j` done. -/
structure TG (x : Ctx) (s j : Nat) (g : Nat → BitVec 64) : Prop where
  lt : j < x.T
  g80 : g 80 = BitVec.ofNat 64 (x.z0 + 4 * s)
  g81 : g 81 = BitVec.ofNat 64 (x.z0 + 4 * s + 4)
  g82 : g 82 = BitVec.ofNat 64 (16 + 48 * j)
  g83 : g 83 = BitVec.ofNat 64 (x.T - j)

/-- The term's coefficient on the lanes. -/
def CoG (x : Ctx) (j : Nat) (g : Nat → BitVec 64) : Prop := ∀ q < 3, ∀ l < 4, g (120 + 4 * q + l) = lm (x.tm j).2 q

/-- The source's four values. -/
def VlG (x : Ctx) (s j : Nat) (g : Nat → BitVec 64) : Prop := ∀ l < 4, g (132 + l) = (x.tv (x.z0 + 4 * s + l) j).lane.toBitVec

/-- Column `i`'s entry and its word `z`. -/
def Ctx.ent (x : Ctx) (i : Nat) : BitVec 64 := reg x.m0 .r8 + BitVec.ofNat 64 (16 * i)
def Ctx.cw (x : Ctx) (i z : Nat) : BitVec 64 := x.cs.getD i 0 + BitVec.ofNat 64 (8 * z)

/-- Over the terms. -/
def LtQ (x : Ctx) (bf : Option (BitVec 64)) (s j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LG x bf s g d ∧ SumG x s j g ∧ TG x s j g ∧ g 84 = x.tp + BitVec.ofNat 64 (48 * j) ∧ g 85 = g 38 + BitVec.ofNat 64 (96 * j)

/-- At a column. -/
def LcQ (x : Ctx) (bf : Option (BitVec 64)) (s j i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LG x bf s g d ∧ SumG x s j g ∧ TG x s j g ∧ CoG x j g ∧ (x.tm j).1 = .col i ∧ g 86 = BitVec.ofNat 64 i ∧ g 88 = x.ent i ∧
    g 140 = x.cw i (x.z0 + 4 * s)

/-- At a product. -/
def LpQ (x : Ctx) (bf : Option (BitVec 64)) (s j i i' : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LG x bf s g d ∧ SumG x s j g ∧ TG x s j g ∧ CoG x j g ∧ (x.tm j).1 = .prod i i' ∧ g 84 = x.tp + BitVec.ofNat 64 (48 * j) ∧
    g 86 = BitVec.ofNat 64 i ∧ g 88 = x.ent i ∧ g 89 = x.ent i' ∧ g 140 = x.cw i (x.z0 + 4 * s) ∧ g 141 = x.cw i' (x.z0 + 4 * s)

/-- At the accumulation. -/
def LkQ (x : Ctx) (bf : Option (BitVec 64)) (s j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LG x bf s g d ∧ SumG x s j g ∧ TG x s j g ∧ CoG x j g ∧ VlG x s j g

/-- At the reduction. -/
def LeQ (x : Ctx) (bf : Option (BitVec 64)) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := LG x bf s g d ∧ SumG x s x.T g

end

public section

section
variable [Kraken.Labels] {x : Ctx}

theorem gOf_ge {n : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q ↦ decide (n ≤ q.1)) = true) {env : Env} :
    ∀ j < n, gOf σ env j = env.vars j := fun j hj ↦ gOf_none fun q hq he ↦ by
  have := List.all_eq_true.mp h q hq
  rw [decide_eq_true_eq] at this
  omega

omit [Kraken.Labels] in
theorem SumG.move {s j : Nat} {g g' : Nat → BitVec 64} (h : SumG x s j g) (hg : ∀ i < 114, 90 ≤ i → g' i = g i) : SumG x s j g' :=
  fun l hl c hc ↦ by
    unfold acL
    rw [hg _ (by omega) (by omega), hg _ (by omega) (by omega)]
    exact h l hl c hc

omit [Kraken.Labels] in
theorem TG.move {s j : Nat} {g g' : Nat → BitVec 64} (h : TG x s j g) (hg : ∀ i < 84, 80 ≤ i → g' i = g i) : TG x s j g' :=
  ⟨h.lt, (hg 80 (by decide) (by decide)).trans h.g80, (hg 81 (by decide) (by decide)).trans h.g81,
    (hg 82 (by decide) (by decide)).trans h.g82, (hg 83 (by decide) (by decide)).trans h.g83⟩

/-- **Bytes of the inputs.** -/
theorem inK_in {a : BitVec 64} {n : Nat} (hi : ∀ i < n, x.inputs (off a i)) (hw : NoWrap a n) {o len : Nat} (h : o + len ≤ n) (hl : 0 < len) :
    InK x .rd (a + BitVec.ofNat 64 o) len := by
  unfold NoWrap at hw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun i hi' ↦ .inl ?_⟩
  rw [add_ofNat]
  exact hi _ (by omega)

/-! ## The columns -/

omit [Kraken.Labels] in
theorem colAt_eq (i z : Nat) : colAt x.colsA i z = (x.cols.getD i []).getD z 0 := by
  simp only [colAt, Ctx.colsA, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases x.cols[i]? <;> simp

/-- **A column that a term reads**, with the rows there. -/
theorem cover (hx : Ok x) {j : Nat} (hj : j < x.T) {i : Nat} (hi : i ∈ srcCols (x.tm j).1) {z : Nat} (hz : z < x.n) :
    ∃ h : i < x.cols.length, x.z0 + z < x.cols[i].length := by
  have := hx.cover (x.tm j) (by rw [tm_getElem hj]; exact Array.getElem_mem _) i hi z hz
  by_cases h : i < x.cols.length
  · refine ⟨h, ?_⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
    simp at this

/-- **A column's word.** -/
theorem col_word (hx : Ok x) {i : Nat} (h : i < x.cols.length) {z : Nat} (hz : z < x.cols[i].length) {d : DataMem}
    (hd : ∀ a, x.inputs a → d.get? a = x.m0.dmem.get? a) {t : Nat} (ht : t < 8) :
    d.get? (x.cw i z + BitVec.ofNat 64 t) = some (byteOf (colAt x.colsA i z).lane.toBitVec t) := by
  have hk := (hx.cols.2.2 i h).2.2.2.2
  have hw := ProverAsm.Commit.X64.Twiddle.KsAt.word hk hz
  have hu : UsizeAt x.m0.dmem (x.cw i z) (x.cols[i].getD z 0).lane.toNat :=
    ⟨UInt64.toNat_lt _, by rw [show (x.cols[i].getD z 0).lane.toNat.toUInt64 = (x.cols[i].getD z 0).lane from UInt64.ofNat_toNat]; exact hw⟩
  rw [hd _ (by unfold Ctx.cw; rw [add_ofNat]; exact hx.wordIn i h _ (by omega)), bytes_of_usizeAt hu t ht, colAt_eq,
    List.getD_eq_getElem?_getD (l := x.cols), List.getElem?_eq_getElem h]
  congr 2
  exact BitVec.eq_of_toNat_eq (by simp)

/-- **A column's entry**, its two words. -/
theorem col_entry (hx : Ok x) {i : Nat} (h : i < x.cols.length) {d : DataMem} (hd : ∀ a, x.inputs a → d.get? a = x.m0.dmem.get? a) :
    UsizeAt d (x.ent i) (x.cs.getD i 0).toNat ∧ UsizeAt d (x.ent i + BitVec.ofNat 64 8) x.cols[i].length := by
  obtain ⟨h1, h2, -⟩ := hx.cols.2.2 i h
  have tr : ∀ {o v : Nat}, o + 8 ≤ 16 * x.cols.length → UsizeAt x.m0.dmem (off (reg x.m0 .r8) o) v → UsizeAt d (off (reg x.m0 .r8) o) v :=
    fun {o v} ho hv ↦ ⟨hv.1, fun t ht ↦ by
      have ht8 : t < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using ht
      have := hv.2 t ht
      unfold off at this ⊢
      rw [add_ofNat] at this ⊢
      rw [hd _ (hx.colIn _ (by omega))]
      exact this⟩
  refine ⟨tr (by omega) h1, ?_⟩
  have := tr (by omega) h2
  unfold off at this
  unfold Ctx.ent
  rw [add_ofNat]
  exact this

theorem col_kinds (hx : Ok x) {i : Nat} (h : i < x.cols.length) {z m : Nat} (hz : z + m ≤ x.cols[i].length) (hm : 0 < m) :
    InK x .rd (x.ent i) 16 ∧ InK x .rd (x.cw i z) (8 * m) :=
  ⟨inK_in hx.colIn hx.cols.1 (by omega) (by decide), inK_in (hx.wordIn i h) (hx.cols.2.2 i h).2.2.2.2.1 (by omega) (by omega)⟩

end

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem inp_move (hx : Ok x) {d d' : MachineData} (h : ∀ a, x.inputs a → d.dmem.get? a = x.m0.dmem.get? a) (hS : Same x d d') :
    ∀ a, x.inputs a → d'.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ by
  rw [hS.1 a fun hf ↦ kb_disj hx (k1 := .frm) (k2 := .rd) (by decide) hf (.inl ha)]
  exact h a ha

theorem coef_move (hx : Ok x) (hA : At k x bf A Q g st) {g' : Nat → BitVec 64} (hb : BufG x bf g') {d' : MachineData}
    {W : BitVec 64 → Prop} (hs : SameOutside st.data.dmem d'.dmem W) (hW : ∀ a, W a → KB x .frm a ∨ x.OutB a)
    (h : Coef x st.data.dmem (g' 38) x.T) : Coef x d'.dmem (g' 38) x.T := by
  obtain ⟨⟨-, σ, -, hbf⟩, -⟩ := hA.p
  cases bf with
  | none => intro j hj; have := hb.1; omega
  | some p =>
    have h38 : g' 38 = p := hb.2.2.1
    rw [h38] at h ⊢
    intro j hj q hq l hl t ht
    rw [hs _ fun hw ↦ ?_]
    · exact h j hj q hq l hl t ht
    · have hh := (hbf.2.1.2.2 (96 * j + 32 * q + 8 * l + t) (by show _ < 96 * x.T; omega)).1
      rcases hW _ hw with hw | hw
      · exact kb_disj hx (k1 := .frm) (k2 := .heap) (by decide) hw hh
      · exact kb_disj hx (k1 := .out) (k2 := .heap) (by decide) hw hh

/-- **Across a step that writes the frame only.** -/
theorem LG.move (hx : Ok x) (hA : At k x bf A Q g st) {s : Nat} {g' : Nat → BitVec 64} {d' : MachineData} (h : LG x bf s g st.data)
    (hg : ∀ j < 80, g' j = g j) (hS : Same x st.data d') : LG x bf s g' d' := by
  have hb : BufG x bf g' := by
    have := h.buf
    cases bf with
    | none => exact ⟨this.1, (hg 39 (by decide)).trans this.2⟩
    | some p => exact ⟨this.1, this.2.1, (hg 38 (by decide)).trans this.2.2.1, (hg 39 (by decide)).trans this.2.2.2⟩
  exact ⟨(hg 4 (by decide)).trans h.g4, (hg 8 (by decide)).trans h.g8, (hg 9 (by decide)).trans h.g9, (hg 30 (by decide)).trans h.g30,
    ⟨(hg 35 (by decide)).trans h.tm.1, (hg 36 (by decide)).trans h.tm.2⟩,
    ⟨(hg 71 (by decide)).trans h.kg.1, (hg 72 (by decide)).trans h.kg.2.1, (hg 73 (by decide)).trans h.kg.2.2.1,
      by rw [hg 49 (by decide)]; exact h.kg.2.2.2⟩, hb,
    coef_move hx hA hb hS.1 (fun _ h ↦ .inl h) (by rw [hg 38 (by decide)]; exact h.coef), inp_move hx h.inp hS,
    (hg 45 (by decide)).trans h.g45, (hg 48 (by decide)).trans h.g48, (hg 70 (by decide)).trans h.g70, (hg 46 (by decide)).trans h.g46,
    (hg 47 (by decide)).trans h.g47, fun l hl ↦ (hg _ (by omega)).trans (h.pw l hl), h.lt, hS.slots hx (lanesA_size s) h.sl⟩

/-- **An edge that writes the frame only** to a cut with the regions `l` after the common ones. -/
theorem edgeF (hx : Ok x) (hA : At k x bf A Q g st) {B : Cut2} {Q' : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {ks : List Kd} {p : Nat}
    {bd : List (Sym × Nat)} (hok : eOk σ A B ks p bd S [] = true) {l : List (Nat × Nat)} (hl : B.rs.drop 8 = l) (hp : 8 ≤ p)
    (hk : ∀ i q, l[i]? = some q → InK x (ks.getD i .frm) (gOf σ (A.envAt k g st.data) q.1) q.2 ∧
      (ks.getD i .frm = .heap → HeapIn x bf st.data.dmem (gOf σ (A.envAt k g st.data) q.1) q.2))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bd, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Same x st.data st'.data → Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At k x bf B Q' (gOf σ (A.envAt k g st.data)) st' :=
  edge hx hA hm hpc hok (fun _ h ↦ absurd h not_inLim_nil) (regK hl fun i q h ↦ (hk i q h).1) (regH hl hp fun i q h ↦ (hk i q h).2) hal hbd
    (hQ (same_of hA hm (eOk_parts hok).1 (eOk_parts hok).2.1))

end

end

end ProverAsm.Bus.X64.LeafFill
