module

public import ProverAsm.Bus.X64.Table.Prove.Put
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A write in a held block, and a list of elements by its words

- `loop_down`: a loop, by a number that goes down.
- `win_leaf`: a leaf that writes ranges of the frame and one range of a window of a held block: what the cut keeps, and the bytes that stay.
- `limbW xs w`: word `w` of the elements `xs`. `es_words`, `es_of_words`: the elements in memory, by their words.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters

@[expose] public section

/-- **The leaf writes the ranges `fl` of the frame, a callee's return address, and the range `w` of another region**, has RSP at offset `o` of region `0`, and RBP as the template has it. -/
def WinAt (S : SState) (o : Nat) (fl : List (Nat × Nat)) (w : Nat × Nat × Nat) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && decide (S.reg .rbp = some (.var 18)) && writesWithin S ((0, 0, 8) :: w :: fl.map fun r ↦ (0, r.1 + 8, r.2 + 8)) &&
    (!Nat.beq w.1 0 && fl.all fun r ↦ Nat.ble (r.2 + 8) 3848)

/-- Word `w` of the elements `xs`, three words each. -/
def limbW (xs : List E) (w : Nat) : BitVec 64 := match w % 3 with
  | 0 => (F192.ofE (xs.getD (w / 3) 0)).c0
  | 1 => (F192.ofE (xs.getD (w / 3) 0)).c1
  | _ => (F192.ofE (xs.getD (w / 3) 0)).c2

end

public section

/-- **A loop**, by a number that goes down at each turn. -/
theorem loop_down [Host] {Inv : Nat → MachineState → Prop} {Q : MachineState → Prop} (step : ∀ n st, Inv n st → Eventually (step1 Host.exe) (fun st' ↦ (∃ n' < n, Inv n' st') ∨ Q st') st) (n : Nat) :
    ∀ st, Inv n st → Eventually (step1 Host.exe) Q st := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun st h ↦ (step n st h).bind fun st' h' ↦ h'.elim (fun ⟨n', hn, h'⟩ ↦ ih n' hn st' h') fun h' ↦ .done _ h'

section
variable [Host] {c : TCall} {k : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st st' : MachineState} {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)}

/-- **A leaf that writes a window of a held block**, `a` bytes from its start, and the frame. -/
theorem win_leaf (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : ∀ r ∈ rs, Seen c.S c.m0 st.data.dmem r) (hp : SepRo A.ro 1 rs) {lf : Leaf} (hl : lf.Holds (A.envAt k (gh c vs) st.data) k st') {o f' : Nat} {fl : List (Nat × Nat)} {r lo hi : Nat}
    (hok : WinAt lf.S o fl (r, lo, hi) = true) (ho : o + f' = depth c.m0 + 8) {b : BitVec 64 × Nat} (hb : b ∈ own) {a n : Nat} (hreg : (A.regions (gh c vs))[r]? = some (off b.1 a, n)) (han : a + n ≤ b.2) (hin : hi ≤ n) :
    KeptC c f' σ' lines own st'.data ∧ (∀ bs, (∀ x ∈ bs, x ∈ own) → b ∉ bs → Stay c fl bs st.data st'.data) ∧
      ∀ i < b.2, (i < a + lo ∨ a + hi ≤ i) → st'.data.dmem.get? (off b.1 i) = st.data.dmem.get? (off b.1 i) := by
  simp only [WinAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hok
  have h0 : r ≠ 0 := fun e ↦ by rw [e] at h4; cases h4
  have hbw := (own_live h hb).2.1
  have hbl := (own_live h hb).2.2.2.2.2
  unfold NoWrap at hbw
  have hbase : (off b.1 a).toNat = b.1.toNat + a := toNat_add_ofNat _ _ (by omega)
  have inb : ∀ q, b.1.toNat + a ≤ q.toNat ∧ q.toNat < b.1.toNat + a + n → InRange b.1 b.2 q := fun q hq ↦ (inRange_iff hbw).mpr (by omega)
  obtain ⟨k1, f1, s1⟩ := tmpl_leaf (f' := f') H h hrs hr hp hl h1 ho h3 fun p hm ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl ⟨rfl, Nat.le_add_left _ _⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · refine .inr ⟨h0, fun b' n' hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb'))
      refine ⟨hin, fun q hq ↦ .inr ⟨b, hb, inb q ?_⟩⟩
      have := (inRange_iff (show NoWrap (off b.1 a) n by unfold NoWrap; omega)).mp hq
      omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact .inl ⟨rfl, h5 x hx⟩
  have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ (b.1.toNat + a + lo ≤ q.toNat ∧ q.toNat < b.1.toNat + a + hi) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦ s1 q hq fun p hm hp0 b' n' hb' ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd rfl hp0
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg.symm.trans hb'))
      rw [hbase]
      exact hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact absurd rfl hp0
  have fr : FrSame c.m0 fl st.data.dmem st'.data.dmem := fun i hi hr ↦ f1 i hi fun x hx ↦ by
    have e0 : (r == 0) = false := beq_eq_false_iff_ne.mpr h0
    have hx' : x ∈ (0 - 8, 8 - 8) :: frOf (fl.map fun r ↦ (0, r.1 + 8, r.2 + 8)) := by
      unfold frOf at hx ⊢
      simpa only [List.filter_cons, beq_self_eq_true, e0, ite_true, Bool.false_eq_true, ite_false, List.map_cons] using hx
    rw [frOf_map] at hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact .inr (Nat.zero_le _)
    · exact hr x hx'
  refine ⟨k1, fun bs hs hn ↦ ⟨(tmpl_reg hl h2).trans hbp.symm, fr, fun x hx q hq ↦ same q (h.own_stk H (hs x hx) hq) fun hc ↦ hn (own_eq h (hs x hx) hb hq (inb q (by omega)) ▸ hx),
    fun q hq ↦ same q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hc ↦ h.own_rw H hb (inb q (by omega)) hq⟩, fun i hi hc ↦ ?_⟩
  have e : (off b.1 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  exact same _ (h.own_stk H hb (inRange_lt' hi)) (by rw [e]; omega)

end

/-! ## Elements by their words -/

section
variable {d : DataMem} {p : BitVec 64} {xs : List E}

theorem es_bytes_at (xs : List E) : ∀ {i j : Nat} (hi : i < xs.length) (_ : j < 24), (xs.flatMap E.toBytes)[24 * i + j]? = (xs[i]).toBytes[j]? := by
  induction xs with
  | nil => exact fun hi ↦ absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    intro i j hi hj
    rw [List.flatMap_cons]
    have hx : x.toBytes.length = 24 := rfl
    cases i with
    | zero => rw [List.getElem?_append_left (by omega)]; simp
    | succ i =>
      rw [List.getElem?_append_right (by omega), hx, show 24 * (i + 1) + j - 24 = 24 * i + j by omega, ih (by simpa using hi) hj]
      rfl

/-- The bytes of the elements are those of each. -/
theorem bytes_iff : BytesAt d p (xs.flatMap E.toBytes) ↔ ∀ i (h : i < xs.length), BytesAt d (off p (24 * i)) xs[i].toBytes := by
  have hl := es_len xs
  constructor
  · intro h i hi j hj
    have hj' : j < 24 := hj
    have := h (24 * i + j) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this]
    have e := es_bytes_at xs hi hj'
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj] at e
    exact e
  · intro h i hi
    have hi' : i / 24 < xs.length := by omega
    have h24 : i % 24 < 24 := Nat.mod_lt _ (by decide)
    have := h (i / 24) hi' (i % 24) h24
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
    rw [this]
    have e := es_bytes_at xs hi' h24
    rw [Nat.div_add_mod, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l := (xs[i / 24]).toBytes) h24] at e
    exact e.symm

/-- The words of an element's limbs, from its bytes. -/
theorem words_of_bytes {x : E} (h : BytesAt d p x.toBytes) :
    ProverAsm.Runtime.WordAt d p 8 (F192.ofE x).c0.toNat ∧ ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 8) 8 (F192.ofE x).c1.toNat ∧ ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 16) 8 (F192.ofE x).c2.toNat := by
  have gd : ∀ i (hi : i < 24), x.toBytes[i]'hi = x.toBytes.getD i 0 := fun i hi ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < x.toBytes.length from hi)]; rfl
  refine ⟨ByteWord.word fun i hi ↦ ?_, ByteWord.word fun i hi ↦ ?_, ByteWord.word fun i hi ↦ ?_⟩
  · rw [h i (show i < 24 by omega), gd i (by omega), (limb_bytes x hi).1]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 + i) (show 8 + i < 24 by omega), gd _ (by omega), (limb_bytes x hi).2.1]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (16 + i) (show 16 + i < 24 by omega), gd _ (by omega), (limb_bytes x hi).2.2]

/-- **The elements in memory, by their words.** -/
theorem es_words (h : BytesAt d p (xs.flatMap E.toBytes)) {w : Nat} (hw : w < 3 * xs.length) : ProverAsm.Runtime.WordAt d (off p (8 * w)) 8 (limbW xs w).toNat := by
  have hi : w / 3 < xs.length := by omega
  obtain ⟨h0, h1, h2⟩ := words_of_bytes (bytes_iff.mp h (w / 3) hi)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h1 h2
  unfold limbW
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with e | e | e <;> simp only [e]
  · rw [show 8 * w = 24 * (w / 3) by omega]; exact h0
  · rw [show 8 * w = 24 * (w / 3) + 8 by omega]; exact h1
  · rw [show 8 * w = 24 * (w / 3) + 16 by omega]; exact h2

theorem es_of_words (h : ∀ w < 3 * xs.length, ProverAsm.Runtime.WordAt d (off p (8 * w)) 8 (limbW xs w).toNat) : BytesAt d p (xs.flatMap E.toBytes) := bytes_iff.mpr fun i hi ↦ by
  have key : ∀ j < 3, ProverAsm.Runtime.WordAt d (off p (24 * i + 8 * j)) 8 (limbW xs (3 * i + j)).toNat := fun j hj ↦ by
    have := h (3 * i + j) (by omega)
    rwa [show 8 * (3 * i + j) = 24 * i + 8 * j by omega] at this
  have e : ∀ j < 3, (3 * i + j) / 3 = i ∧ (3 * i + j) % 3 = j := fun j hj ↦ by omega
  have k0 := key 0 (by decide); have k1 := key 1 (by decide); have k2 := key 2 (by decide)
  simp only [limbW, e 0 (by decide), e 1 (by decide), e 2 (by decide), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at k0 k1 k2
  refine limbs_at k0 ?_ ?_
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact k1
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact k2

end

end

#guard_axioms win_leaf
#guard_axioms es_of_words

end ProverAsm.Bus.X64.Table.Prove
