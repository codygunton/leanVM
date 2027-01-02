module

public import ProverX64V3Clmul.Whir.ExtendTable.Facts
public import ProverX64V3Clmul.Whir.ExtendTable.Edges

/-!
# `stack_open::basis::extend_table`: what its steps share

- `reg1`, `reg2`, `reg3`, `reg50`: the regions of the cuts. `alA`: an alias.
- `HasE.put`: elements that a step writes. `win_el`, `wr_el`: the elements of a written window, and its bytes. `load_el`: a limb that a step loads.
- `fac_of`: a factor, loaded.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Statement.Commit (off)
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.ChunkWalk (limb)
open ProverAsm.Model.Whir.StackOpen (Factor)
open ProverAsm.Contract.Whir (FactorAt EAt BoolAt)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **At cut `B`**, with the facts `F`. -/
def AtV [Host] (x : Fx) (k : Nat) (w : BitVec 64 × Nat) (B : Cut2) (F : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, HAt x k B (blk w) F g st

end

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : BitVec 64 × Nat} {g : Nat → BitVec 64} {d : MachineData} {i : Nat}

omit [Host] in
theorem blk_mem (w : BitVec 64 × Nat) : (w.1, 24 * w.2) ∈ blk w := List.mem_singleton_self _

/-- The numbers of the loop over the factors. -/
theorem nums (hv : Ok' x v) (hi : i < v.n) : 0 < 2 ^ i ∧ 2 ^ i + 2 ^ i ≤ 2 ^ v.n ∧ v.s + 2 ^ v.n ≤ 2 ^ 51 := by
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hi)
  have h2 := Nat.pow_succ 2 i
  exact ⟨Nat.two_pow_pos _, by rw [Nat.succ_eq_add_one] at h1; omega, hv.few⟩

/-! ## The regions -/

/-- The `Vec` is apart from a part of the block. -/
theorem sep_hdr (hv : Ok' x v) (hp : Hp x (blk w) d) {b : BitVec 64} {n : Nat} (hb : Part (w.1, 24 * w.2) b n) : Apart v.v 24 b n :=
  ChunkWalk.apart_of (by decide) hb.choose_spec.2.2 fun i hi j hj e ↦ (hv.ok.base_off (hp.byte (blk_mem w) (hb.in_ hj)).2).1 (.inr (by rw [← e]; exact hv.rv.2.2 i hi))

theorem Base.ro (h : Base v w g) (hv : Ok' x v) {l : List (Nat × Nat)} (hl : AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) l) :
    AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) ((18, 16) :: (34, 16) :: l) := ⟨by show In x.Rd (g 18) 16; rw [h.g18]; exact hv.rt1, by show In x.Rd (g 34) 16; rw [h.g34]; exact hv.rt2, hl⟩

theorem Base.hdr (h : Base v w g) (hv : Ok' x v) : In x.Wr (g 5) 24 ∨ Bl (blk w) (g 5) 24 := .inl (by rw [h.g5]; exact hv.rv)

theorem reg1 (hv : Ok' x v) (h : Base v w g) (hp : Hp x (blk w) d) {B : Cut2} (hs : Shape L [] [] [(5, 24)] B) : HeapWalk.Regs x B (blk w) g :=
  hs.good hv.F.symm (by decide) hv.ok hp (h.ro hv trivial) trivial ⟨h.hdr hv, trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩

theorem reg2 (hv : Ok' x v) (h : Base v w g) (hp : Hp x (blk w) d) {B : Cut2} {j n : Nat} (hs : Shape L [] [] [(5, 24), (j, n)] B) (hj : Part (w.1, 24 * w.2) (g j) n) :
    HeapWalk.Regs x B (blk w) g :=
  hs.good hv.F.symm (by decide) hv.ok hp (h.ro hv trivial) trivial ⟨h.hdr hv, .inr ⟨_, blk_mem w, hj⟩, trivial⟩
    (List.pairwise_pair.mpr (by show Apart (g 5) 24 (g j) n; rw [h.g5]; exact sep_hdr hv hp hj)) ⟨trivial, trivial, trivial⟩

theorem reg3 (hv : Ok' x v) (h : Base v w g) (hp : Hp x (blk w) d) {B : Cut2} {a b : Nat} (hs : Shape L [] [] [(5, 24), (50, 24), (51, 24)] B)
    (h1 : g 50 = w.1 + BitVec.ofNat 64 (24 * a)) (h2 : g 51 = w.1 + BitVec.ofNat 64 (24 * b)) (hab : a < b) (hb : b < w.2) : HeapWalk.Regs x B (blk w) g := by
  have p1 : Part (w.1, 24 * w.2) (g 50) 24 := ⟨24 * a, h1, by show 24 * a + 24 ≤ 24 * w.2; omega, by decide⟩
  have p2 : Part (w.1, 24 * w.2) (g 51) 24 := ⟨24 * b, h2, by show 24 * b + 24 ≤ 24 * w.2; omega, by decide⟩
  refine hs.good hv.F.symm (by decide) hv.ok hp (h.ro hv trivial) trivial ⟨h.hdr hv, .inr ⟨_, blk_mem w, p1⟩, .inr ⟨_, blk_mem w, p2⟩, trivial⟩ ?_ ⟨trivial, trivial, trivial, trivial⟩
  refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, List.pairwise_pair.mpr ?_⟩
  · show Apart (g 5) 24 (g q.1) q.2
    rw [h.g5]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact sep_hdr hv hp p1
    · obtain rfl := List.mem_singleton.mp hq; exact sep_hdr hv hp p2
  · show Apart (g 50) 24 (g 51) 24
    rw [h1, h2]
    exact Part.apart (c := (w.1, 24 * w.2)) (hp.noWrap (blk_mem w)) (by simp only; omega) (by simp only; omega) (by omega) (by decide) (by decide)

theorem reg50 (hv : Ok' x v) (h : Lp v w i g) (hp : Hp x (blk w) d) {B : Cut2} (hs : Shape L [(30, 32)] [] [(5, 24)] B) : HeapWalk.Regs x B (blk w) g := by
  have hi := h.lt
  refine hs.good hv.F.symm (by decide) hv.ok hp (h.ro hv ⟨?_, trivial⟩) trivial ⟨h.hdr hv, trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩
  show In x.Rd (g 30) 32
  rw [h.g30]
  exact (hv.rf (by omega)).part (by omega) (by decide)

/-- **An alias**: an address `o` bytes further than a region's base. -/
theorem alA {B : Cut2} {r sz : Nat} {b a p : BitVec 64} {m m' o : Nat} (hb : (B.regions g)[r]? = some (b, sz)) (ha : a = p + BitVec.ofNat 64 m) (hp : b = p + BitVec.ofNat 64 m') (ho : m = m' + o) :
    a = (B.envAt k g d).base r + BitVec.ofInt 64 (o : Int) := by
  rw [show (B.envAt k g d).base r = b from Env.base_eq hb, ha, hp, BitVec.ofInt_natCast, shift_add, ho]

theorem al0 {B : Cut2} {r sz : Nat} {b a : BitVec 64} (hb : (B.regions g)[r]? = some (b, sz)) (ha : a = b) : a = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [show (B.envAt k g d).base r = b from Env.base_eq hb, ha]; exact (BitVec.add_zero _).symm

/-! ## Elements that a step writes -/

/-- The element of a byte in a written window. -/
theorem win_el (hp : Hp x (blk w) d) {env : Env} {r a c i u : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, 24 * c)) (hb : b = w.1 + BitVec.ofNat 64 (24 * a)) (ha : a + c ≤ w.2)
    (hi : i < w.2) (hu : u < 24) (h : InLim env [(r, 0, 24 * c)] (w.1 + BitVec.ofNat 64 (24 * i + u))) : a ≤ i ∧ i < a + c := by
  have hz := (hp.size (blk_mem w)).2.2.2
  simp only at hz
  subst hb
  obtain ⟨t, -, ht, e⟩ := inLim_win h hr (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
  rw [shift_add] at e
  have := (addr_inj (by omega) (by omega)).mp e
  omega

/-- **The bytes that a leaf wrote**, word by word. -/
theorem wr_el {A : Cut2} {S : SState} {st st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data) {r sz m : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hm8 : 8 * m ≤ sz)
    {f : Nat → Sym} (hf : ∀ l < m, ∀ t < 8, findWrite r (8 * l + t) S.mem = some (f l, t)) {u : Nat} (hu : u < 8 * m) :
    st'.data.dmem.get? (b + BitVec.ofNat 64 u) = some (NativeRustcX64.Sym.byteOf ((f (u / 8)).eval (A.envAt k g st.data)) (u % 8)) := by
  have h := HAt.wrote hm hb (o := 8 * (u / 8)) (by omega) (hf (u / 8) (by omega)) (u % 8) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at h

omit [Host] in
/-- **The list after a step**: the elements of `Q` are written, the others stay. -/
theorem HasE.put {n n' : Nat} {F F' : Nat → E} {d d' : DataMem} {W : BitVec 64 → Prop} (h : HasE n F w.1 d) (hs : Same x (blk w) d d' W) (hn : n' ≤ w.2) (Q : Nat → Prop)
    (hW : ∀ i < w.2, ∀ u < 24, W (w.1 + BitVec.ofNat 64 (24 * i + u)) → Q i)
    (hQ : ∀ i < n', (Q i ∧ ∀ u < 24, d'.get? (w.1 + BitVec.ofNat 64 (24 * i + u)) = some (NativeRustcX64.Sym.byteOf (limb (F' i) (u / 8)) (u % 8))) ∨ (¬ Q i ∧ i < n ∧ F' i = F i)) :
    HasE n' F' w.1 d' := h.upd fun i hi ↦ by
  rcases hQ i hi with h | ⟨h1, h2, h3⟩
  · exact .inr h.2
  · exact .inl ⟨h2, h3, fun u hu ↦ hs _ (.inr (.inr ⟨_, blk_mem w, inRange_lt (by show _ < 24 * w.2; omega)⟩)) fun hw ↦ h1 (hW i (by omega) u hu hw)⟩

omit [Host] in
/-- A step that writes none of the list. -/
theorem HasE.stay {n : Nat} {F : Nat → E} {d d' : DataMem} {env : Env} (h : HasE n F w.1 d) (hs : Same x (blk w) d d' (InLim env [])) (hn : n ≤ w.2) : HasE n F w.1 d' :=
  h.keep hs hn fun _ _ ↦ noW

/-- A step that writes the `Vec`'s length only. -/
theorem HasE.hdr (hv : Ok' x v) (hb : Base v w g) {n : Nat} {F : Nat → E} {d d' : MachineData} {env : Env} (h : HasE n F w.1 d.dmem) (hp : Hp x (blk w) d')
    (hr : env.regions[3]? = some (g 5, 24)) (hs : Same x (blk w) d.dmem d'.dmem (InLim env [(3, 16, 24)])) (hn : n ≤ w.2) : HasE n F w.1 d'.dmem :=
  h.keep hs hn (offWr hv.ok hp (blk_mem w) hr (by rw [hb.g5]; exact hv.rv) (Nat.le_refl _))

/-! ## Loads -/

/-- A word, loaded from its bytes. -/
theorem load_w {env : Env} {r o : Nat} {a y : BitVec 64} (h : env.base r + BitVec.ofNat 64 o = a) (hb : ∀ t < 8, env.mem0.get? (a + BitVec.ofNat 64 t) = some (NativeRustcX64.Sym.byteOf y t)) :
    (Sym.load r o 8).eval env = y := by
  refine (load_num h).trans ?_
  rw [(ChunkWalk.wordAt_of_bytes hb).2]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.isLt])

/-- **A limb of an element of the list, loaded.** -/
theorem load_el {A : Cut2} {d : MachineData} {n r j sz : Nat} {F : Nat → E} {b : BitVec 64} (h : HasE n F w.1 d.dmem) (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = w.1 + BitVec.ofNat 64 (24 * j)) (hn : j < n)
    {l : Nat} (hl : l < 3) : (Sym.load r (8 * l) 8).eval (A.envAt k g d) = limb (F j) l := by
  refine load_w (a := w.1 + BitVec.ofNat 64 (24 * j + 8 * l)) (by rw [show (A.envAt k g d).base r = b from Env.base_eq hb, hj, shift_add]) fun t ht ↦ ?_
  have := h j hn (8 * l + t) (by omega)
  rw [show (8 * l + t) / 8 = l by omega, show (8 * l + t) % 8 = t by omega] at this
  rw [shift_add, Nat.add_assoc]; exact this

/-- A byte, loaded and extended. -/
theorem load_b {env : Env} {r o : Nat} {b : UInt8} (h : env.mem0.get? (env.base r + BitVec.ofNat 64 o) = some b) : (Sym.un (.zext .W8) .W32 (.load r o 1)).eval env = BitVec.ofNat 64 b.toNat := by
  have e : (Sym.load r o 1).eval env = BitVec.ofNat 64 b.toNat := by
    show env.load r o 1 = _
    unfold Env.load
    have : (List.range 1).map (fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) = [b] := by
      show [(env.mem0.get? (env.base r + BitVec.ofNat 64 (o + 0))).getD 0] = _
      rw [Nat.add_zero, h]; rfl
    rw [this]; simp [Int.ofBytes]
  show UnOp.apply (.zext .W8) .W32 _ = _
  rw [e]
  have hb := UInt8.toNat_lt b
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The factor in the ghosts**, from the loads at its place. -/
theorem fac_of (hv : Ok' x v) (hx : Hp x (blk w) d) (h : Lp v w i g) {env : Env} (hm : env.mem0 = d.dmem) (hb : env.base 3 = g 30) {g' : Nat → BitVec 64}
    (e1 : g' 31 = (Sym.un (.zext .W8) .W32 (.load 3 0 1)).eval env) (e2 : g' 32 = (Sym.un (.zext .W8) .W32 (.load 3 1 1)).eval env) (e3 : g' 33 = (Sym.load 3 8 8).eval env)
    (e4 : g' 35 = (Sym.load 3 16 8).eval env) (e5 : g' 36 = (Sym.load 3 24 8).eval env) : Fac g' (v.fac i) := by
  have hi := h.lt
  have hf := hv.facs i hi
  rw [show v.fac i = v.fs[i]'hi from List.getD_eq_getElem _ _ hi]
  have rd : ∀ o < 32, env.mem0.get? (env.base 3 + BitVec.ofNat 64 o) = x.m0.dmem.get? (v.f + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) := fun o ho ↦ by
    rw [hm, hb, h.g30]
    refine hx.read hv.ok ?_
    rw [shift_add]
    exact (hv.rf (by omega)).2.2 _ (by omega)
  generalize v.fs[i]'hi = f at hf ⊢
  cases f with
  | fixed b =>
    obtain ⟨h1, h2⟩ := hf
    have h1 := h1 0 (by decide)
    have h2 := h2 0 (Nat.zero_lt_one)
    refine ⟨e1.trans ((load_b ((rd 0 (by decide)).trans h1)).trans rfl), e2.trans ((load_b (b := if b then 1 else 0) ((rd 1 (by decide)).trans ?_)).trans (by cases b <;> rfl))⟩
    rw [shift_add] at h2
    exact h2
  | eq p =>
    obtain ⟨h1, h2⟩ := hf
    have h1 := h1 0 (by decide)
    have hl : ∀ l < 3, (Sym.load 3 (8 + 8 * l) 8).eval env = limb p l := fun l hl ↦ load_w rfl fun t ht ↦ by
      have h3 := h2 (8 * l + t) (by rw [ChunkWalk.length_eBytes]; omega)
      have h4 := ChunkWalk.byte_toBytes p (i := 8 * l + t) (by omega)
      rw [show (8 * l + t) / 8 = l by omega, show (8 * l + t) % 8 = t by omega, List.getD_eq_getElem _ _ (by rw [ChunkWalk.length_eBytes]; omega)] at h4
      rw [shift_add, rd _ (by omega), ← h4]
      rw [← h3]
      unfold off
      rw [shift_add, shift_add, shift_add]
      congr 3; omega
    exact ⟨e1.trans ((load_b ((rd 0 (by decide)).trans h1)).trans rfl), e3.trans (hl 0 (by decide)), e4.trans (hl 1 (by decide)), e5.trans (hl 2 (by decide))⟩

/-! ## Numbers -/

/-- The complement of a number. -/
theorem nv_com {E : Env} {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : (Sym.un .not .W64 a).eval E = BitVec.ofNat 64 (2 ^ 64 - 1 - m) := by
  show UnOp.apply .not .W64 (a.eval E) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- A sum that wraps. -/
theorem num_wrap {a b : Nat} (h : a = b + 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
  subst h
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)

theorem nv_x3 {E : Env} {a : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (h : n = 3 * m) : (x3 a).eval E = BitVec.ofNat 64 n :=
  (nv_add ha (nv_mul ha 2)).trans (num_eq (by omega))

theorem nv_over' {E : Env} {a b : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) : (over a b).eval E = decide (n < m) := by
  have h1 := nv_not (nv_lt ha hb hm hn)
  have h2 := nv_not (nv_eq ha hb hm hn)
  show ((SBool.not _).eval E && (SBool.not _).eval E) = _
  rw [h1, h2, ← Bool.decide_and, decide_eq_decide]
  omega

theorem nv_le {E : Env} {a b : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval E = decide (m ≤ n) := by
  show ((SBool.cmp _ _ _ _).eval E || (SBool.cmp _ _ _ _).eval E) = _
  rw [nv_lt ha hb hm hn, nv_eq ha hb hm hn, ← Bool.decide_or, decide_eq_decide]
  omega

theorem nv_zero {E : Env} {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = decide (m = 0) := by
  have := nv_eq (nv_and2 ha ha) (nv_lit 0) (by rw [Nat.and_self]; exact hm) (by decide)
  rwa [Nat.and_self] at this

omit [Host] in
theorem limb_one (l : Nat) : limb (1 : E) l = BitVec.ofNat 64 (if l = 0 then 1 else 0) := by
  unfold ChunkWalk.limb
  split
  · rfl
  · split <;> rfl

end

end

end ProverX64V3Clmul.Whir.ExtendTable
