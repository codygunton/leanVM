module

public import ProverAsm.Bus.X64.TableInputs.Scaled.Facts
public import ProverAsm.Bus.X64.TableInputs.Scaled.Walk
import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# `BusForm::scaled`: what the walks load, and the blocks across a leaf

`Inp`: the entry state's facts on the inputs. `form_load`, `w_load`, `c_load`, `p_load`: the loads from the read-only
regions. `Held.esAt_kept`, `Held.prodsAt_kept`: a block's contents across a leaf that writes elsewhere. `bases`: the
ghosts of the fixed regions; `loop_al`: the loops' aliases.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 mul64 load_limb_at esAt_get)

set_option Elab.async false

@[expose] public section

/-- **The inputs at the entry.** -/
structure Inp [Kraken.Labels] (f : BusForm) (w : E) (cp pp : BitVec 64) (m : MachineData) : Prop where
  cpt : UsizeAt m.dmem (off (reg m .rsi) 8) cp.toNat
  n : UsizeAt m.dmem (off (reg m .rsi) 16) f.coeffs.size
  ppt : UsizeAt m.dmem (off (reg m .rsi) 32) pp.toNat
  k : UsizeAt m.dmem (off (reg m .rsi) 40) f.prods.length
  c : EsAt m.dmem (off (reg m .rsi) 48) [f.constant]
  cs : EsAt m.dmem cp f.coeffs.toList
  ps : ProdsAt m.dmem pp f.prods
  w : EsAt m.dmem (reg m .rdx) [w]
  tab : BytesAt m.dmem tabA reduceNibbles
  al : tabA.toNat % 16 = 0
  nl : 24 * f.coeffs.size < 2 ^ 64
  kl : 40 * f.prods.length < 2 ^ 64

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 d : MachineData} {bl : List Blk} {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
  {blf : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {env : Env} {Sy : SState}
  {lim : List (Nat × Nat × Nat)}

omit [Host] in
theorem lt_of_noWrap {a : BitVec 64} {n : Nat} (h0 : a ≠ 0) (h : NoWrap a n) : n < 2 ^ 64 := by
  have : 0 < a.toNat := Nat.pos_of_ne_zero fun h' ↦ h0 (BitVec.eq_of_toNat_eq h')
  unfold NoWrap at h
  omega

omit [Host] in
theorem es_of_bytes {d : DataMem} {a : BitVec 64} {x : E} (hw : NoWrap a 24) (h : BytesAt d a x.toBytes) :
    EsAt d a [x] := ⟨by simpa using hw, by simpa using h⟩

omit [Host] in
theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := add_ofNat a i j

theorem inp_of (hS : fsz ≤ S) (h : ScaledPre rt S σ0 f w cp pp m0) : Inp f w cp pp m0 := by
  have C := ctx_of hS h
  obtain ⟨-, -, -, ⟨⟨⟨c1, a0, a8, a16, -, -, hc0, -⟩, hcs⟩, ⟨⟨c2, b0, b8, b16, -, -, hp0, -⟩, hps⟩, hc⟩, hw, ht, hal,
    -⟩ := h
  rw [off_off] at b8 b16
  have hform : NoWrap (reg m0 .rsi) 72 := C.nw (r := (reg m0 .rsi, 72)) (by simp [ros, scaledReads])
  exact ⟨a8, by rw [Array.length_toList] at a16; exact a16, b8, b16,
    es_of_bytes (noWrap_sub (o := 48) hform (by decide) (by decide)) hc, hcs, hps, hw,
    (ht (".LCPI334_0", reduceNibbles) (by simp [scaledTables])).1.1, hal,
    lt_of_noWrap hc0 (by have := hcs.1; rwa [Array.length_toList] at this), lt_of_noWrap hp0 hps.1⟩

/-! ## The loads -/

section
variable (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) (H : Held rt S 72 σ0 m0 bl σ d)
  (he : env.mem0 = d.dmem)
include C I H he

/-- **The form's words**, from region 2. -/
theorem form_load (hb : env.base 2 = reg m0 .rsi) : env.load 2 8 8 = cp ∧
    env.load 2 16 8 = BitVec.ofNat 64 f.coeffs.size ∧ env.load 2 32 8 = pp ∧
    env.load 2 40 8 = BitVec.ofNat 64 f.prods.length ∧
    ∀ j : Fin 3, env.load 2 (48 + 8 * j.val) 8 = (f.constant.limb j).lane.toBitVec := by
  have hu : ∀ {o n : Nat}, o + 8 ≤ 72 → UsizeAt m0.dmem (off (reg m0 .rsi) o) n → env.load 2 o 8 = BitVec.ofNat 64 n :=
    fun ho h ↦ load_usize hb (by
      rw [he]
      exact H.usize h fun i hi ↦ by rw [off, add_ofNat]; exact rd_form C (by omega))
  refine ⟨?_, hu (by decide) I.n, ?_, hu (by decide) I.k, fun j ↦
    load_limb_at (a := off (reg m0 .rsi) 48) (by rw [hb]) ?_
    j⟩
  · rw [hu (by decide) I.cpt]; simp
  · rw [hu (by decide) I.ppt]; simp
  · rw [he]
    refine H.esAt I.c fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    rw [off, add_ofNat]
    exact rd_form C (by omega)

/-- **`w`'s limbs**, from region 3. -/
theorem w_load (hb : env.base 3 = reg m0 .rdx) (j : Fin 3) : env.load 3 (8 * j.val) 8 = (w.limb j).lane.toBitVec := by
  refine LayoutTables.load_limb hb ?_ j
  rw [he]
  exact H.esAt I.w fun i hi ↦ rd_w C (by simpa using hi)

/-- **Coefficient `i`'s limbs**, from region 6. -/
theorem c_load {i : Nat} (hi : i < f.coeffs.size) (hb : env.base 6 = cp + BitVec.ofNat 64 (24 * i)) (j : Fin 3) :
    env.load 6 (0 + 8 * j.val) 8 = (f.coeffs[i].limb j).lane.toBitVec := by
  refine load_limb_at (a := cp + BitVec.ofNat 64 (24 * i)) (by rw [hb]; exact BitVec.add_zero _) ?_ j
  have h := H.esAt I.cs fun i hi ↦ rd_cs C (by simpa using hi)
  have := esAt_get h (i := i) (by simpa using hi)
  rw [he]
  simpa using this

/-- **Product `i`'s words**, from region 6. -/
theorem p_load {i : Nat} (hi : i < f.prods.length) (hb : env.base 6 = pp + BitVec.ofNat 64 (40 * i)) :
    env.load 6 0 8 = BitVec.ofNat 64 f.prods[i].1 ∧ env.load 6 8 8 = BitVec.ofNat 64 f.prods[i].2.1 ∧
      ∀ j : Fin 3, env.load 6 (16 + 8 * j.val) 8 = (f.prods[i].2.2.limb j).lane.toBitVec := by
  obtain ⟨h1, h2, h3⟩ := I.ps.2 i hi
  have hr : ∀ {o l : Nat}, o + l ≤ 40 → ∀ t < l, Rd S 72 σ0 m0 (off pp (40 * i + o) + BitVec.ofNat 64 t) :=
    fun ho t ht ↦ by rw [off, add_ofNat]; exact rd_ps C (by omega)
  have ho : ∀ o, off (pp + BitVec.ofNat 64 (40 * i)) o = off pp (40 * i + o) := fun o ↦ add_ofNat _ _ _
  refine ⟨load_usize hb ?_, load_usize hb ?_, fun j ↦ load_limb_at (a := off pp (40 * i + 16)) ?_ ?_ j⟩
  · rw [he, ho]
    exact H.usize h1 (hr (o := 0) (by decide))
  · rw [he, ho]
    exact H.usize h2 (hr (by decide))
  · rw [hb]
    exact ho 16
  · rw [he]
    exact H.esAt (es_of_bytes (noWrap_sub I.ps.1 (by decide) (by omega)) h3) (hr (l := 24) (by decide))

end

/-! ## The cuts' ghosts -/

/-- **The fixed regions' bases at a cut.** -/
theorem bases (hA : AtS k rt S fsz 72 σ0 m0 A blf P g st) (hr : A.rs.take 6 = rs0) (hl : A.labels = labsAt) :
    Bases (m0 := m0) g := by
  have hget : ∀ {r : Nat} {q : Nat × Nat}, rs0[r]? = some q → (A.regions g)[r]? = some (g q.1, q.2) := fun {r q} h ↦ by
    refine rs_get ?_ g
    have h6 : r < 6 := (List.getElem?_eq_some_iff.mp h).1
    rw [← hr, List.getElem?_take_of_lt h6] at h
    exact h
  have hlab : ∀ {l r}, A.labels.lookup l = some r → (A.envAt k g st.data).base r = (Kraken.label! l).toBitVec :=
    fun h ↦ hA.m.labels _ _ h
  refine ⟨hA.fixed.regs .rsi, hA.fixed.regs .rdx, ?_, ?_⟩
  · have := hlab (l := gotLabel "malloc") (r := 4) (by rw [hl]; decide +kernel)
    rw [Env.base_eq (env := A.envAt k g st.data) (hget (r := 4) (q := (18, 8)) rfl)] at this
    exact this
  · have := hlab (l := ".LCPI334_0") (r := 5) (by rw [hl]; decide +kernel)
    rw [Env.base_eq (env := A.envAt k g st.data) (hget (r := 5) (q := (19, 16)) rfl)] at this
    exact this

/-- **A loop's aliases.** -/
theorem loop_al {a b rd o : Nat} (hrs : B.rs = rs0 ++ [(40, rd), (41, rd)])
    (hal : B.aliases = [(key a, 6, (o : Int)), (key b, 7, (o : Int))]) (h6 : g a + g 27 = g 40 + BitVec.ofNat 64 o)
    (h7 : g b + g 27 = g 41 + BitVec.ofNat 64 o) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have b6 : (B.envAt k g d).base 6 = g 40 := Env.base_eq (b := g 40) (n := rd) (by
    show (B.regions g)[6]? = _; rw [Cut.regions_get, hrs]; rfl)
  have b7 : (B.envAt k g d).base 7 = g 41 := Env.base_eq (b := g 41) (n := rd) (by
    show (B.regions g)[7]? = _; rw [Cut.regions_get, hrs]; rfl)
  rw [hal]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g a) (g 27) = _
    rw [add64, b6, BitVec.ofInt_natCast, h6]
  · show BinOp.apply .add .W64 (g b) (g 27) = _
    rw [add64, b7, BitVec.ofInt_natCast, h7]

/-- **The size of a block**, as the code computes it. -/
theorem bytesS_eval {s : Sym} {n a : Nat} (h : s.eval env = BitVec.ofNat 64 n) (hl : 8 * (a + 1) * n < 2 ^ 64) :
    ((bytesS s a).eval env).toNat = 8 * (a + 1) * n := by
  simp only [bytesS, Sym.eval, add64, mul64, h]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    show n * 8 + n * 8 * a = 8 * (a + 1) * n by ring, Nat.mod_eq_of_lt hl]

/-! ## The blocks -/

omit [Host] in
theorem in_bl1 {i : Nat} (hi : i < 24 * f.coeffs.size) : InRegions (bl1 f g) (g 25 + BitVec.ofNat 64 i) := by
  refine ⟨(g 25, 24 * f.coeffs.size), ?_, inRange_base hi⟩
  rw [bl1, bufBlock, ite_eq_right (by omega)]
  exact List.mem_singleton_self _

omit [Host] in
theorem in_bl2 {i : Nat} (hi : i < 40 * f.prods.length) : InRegions (bl2 f g) (g 26 + BitVec.ofNat 64 i) := by
  refine ⟨(g 26, 40 * f.prods.length), List.mem_append_left _ ?_, inRange_base hi⟩
  rw [bufBlock, ite_eq_right (by omega)]
  exact List.mem_singleton_self _

omit [Host] in
theorem bl1_bl2 {a : BitVec 64} (h : InRegions (bl1 f g) a) : InRegions (bl2 f g) a :=
  let ⟨b, hb, ha⟩ := h
  ⟨b, List.mem_append_right _ hb, ha⟩

/-- The two blocks share no byte. -/
theorem blk_apart (H : Held rt S 72 σ0 m0 (bl2 f g) σ d) {i : Nat} (hi : i < 24 * f.coeffs.size) :
    ¬ InRange (g 26) (40 * f.prods.length) (g 25 + BitVec.ofNat 64 i) := fun h ↦ by
  have hk : 40 * f.prods.length ≠ 0 := fun h0 ↦ by
    unfold InRange at h
    omega
  have e : bl2 f g = (g 26, 40 * f.prods.length) :: ([] ++ (g 25, 24 * f.coeffs.size) :: []) := by
    rw [bl2, bl1, bufBlock, bufBlock, ite_eq_right hk, ite_eq_right (by omega)]
    rfl
  rw [e] at H
  exact apart_no_byte (H.block_map (b := (g 26, _)) (by simp)).2 (H.block_map (b := (g 25, _)) (by simp)).2
    H.blocks_apart h (inRange_base hi)

/-- A leaf that writes nothing. -/
theorem same_nil (hA : AtS k rt S fsz 72 σ0 m0 A blf P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) (a : BitVec 64) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun ⟨_, hq, _⟩ ↦ nomatch hq

omit [Host] in
theorem ww_edge {σs : List (Nat × Sym)} {p : Nat} (h : edgeOk2 σs A B p Sy lim = true) :
    writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
theorem ww_exit {n : Nat} {a : Sym} (h : exitOk n A.toCut Sy a lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

omit [Host] in
/-- **The first buffer's contents** in a memory that agrees on its block. -/
theorem V1.congr {d d' : DataMem} (h : V1 f w g d)
    (hs : ∀ a, InRegions (bl1 f g) a → d'.get? a = d.get? a) : V1 f w g d' :=
  ⟨h.1, h.2.1, esAt_congr h.2.2 fun _ hi ↦ hs _ (in_bl1 (by rwa [csOf_length] at hi))⟩

omit [Host] in
/-- Both buffers' contents. -/
theorem V2.congr {d d' : DataMem} (h : V2 f w g d)
    (hs : ∀ a, InRegions (bl2 f g) a → d'.get? a = d.get? a) : V2 f w g d' :=
  ⟨h.1.congr fun a ha ↦ hs a (bl1_bl2 ha), h.2.1, h.2.2.1,
    prodsAt_congr h.2.2.2.1 fun _ hi ↦ hs _ (in_bl2 (by rwa [psOf_length] at hi)), h.2.2.2.2⟩

omit [Host] in
theorem L1.congr {i : Nat} {d d' : DataMem} (h : L1 f w cp i g d) (hs : ∀ a, d'.get? a = d.get? a) :
    L1 f w cp i g d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, esAt_congr h10 fun _ _ ↦ hs _⟩

omit [Host] in
theorem L2.congr {i : Nat} {d d' : DataMem} (h : L2 f w pp i g d) (hs : ∀ a, d'.get? a = d.get? a) :
    L2 f w pp i g d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1.congr fun _ _ ↦ hs _, h2, h3, h4, h5, h6, h7, h8, h9, h10, prodsAt_congr h11 fun _ _ ↦ hs _⟩

omit [Host] in
/-- The scaled coefficients, one at a time. -/
theorem csOf_get {i : Nat} (h : i < f.coeffs.size) : (csOf f w)[i]? = some (f.coeffs[i] * w) := by
  simp [scaledForm, h]

omit [Host] in
/-- The scaled products, one at a time. -/
theorem psOf_get {i : Nat} (h : i < f.prods.length) :
    (psOf f w)[i]? = some (f.prods[i].1, f.prods[i].2.1, f.prods[i].2.2 * w) := by
  show (f.prods.map _)[i]? = _
  rw [List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

end

end ProverAsm.Bus.X64.TableInputs.Scaled
