module

public import ProverAsm.Bus.X64.Table.Prove.Form.Base
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The input of a table in memory, and the `Vec`s of the form

- `Good.recd_word`, `Good.coef`, `Good.prod`: the words of the table's record, of a coefficient, of a product, at any state of the body.
- `Buf d v K r l`: the buffer `v` holds the records `l`, of `K` words each.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The buffer `v` holds the records `l`**, of `K` words each. -/
structure Buf {α : Type} [Inhabited α] (d : DataMem) (v : VecHdr) (K : Nat) (r : α → Nat → BitVec 64) (l : List α) : Prop where
  le : l.length ≤ v.cap.toNat
  size : 8 * K * v.cap.toNat < 2 ^ 63
  ne : v.ptr ≠ 0
  al : v.ptr.toNat % 8 = 0
  ws : Ws d v.ptr (recW K r l) (K * l.length)

end

public section

section
variable {α : Type} [Inhabited α] {d d' : DataMem} {v v' : VecHdr} {K : Nat} {r : α → Nat → BitVec 64} {l : List α}

/-- The block of a `Vec` that is not empty. -/
theorem block_pos {s : Nat} (h : 0 < v.cap.toNat) : v.block s = [(v.ptr, s * v.cap.toNat)] := by
  unfold VecHdr.block
  rw [ite_eq_right_iff.mpr fun e ↦ ?_]
  rw [e] at h; exact absurd h (Nat.lt_irrefl _)

theorem Buf.nil (h0 : v.cap = 0) (hp : v.ptr = 8) : Buf d v K r [] := ⟨Nat.zero_le _, by rw [h0]; exact Nat.two_pow_pos _, by rw [hp]; decide, by rw [hp]; rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem Buf.same (h : Buf d v K r l) (hs : ∀ b ∈ v.block (8 * K), Same d d' b.1 b.2) : Buf d' v K r l := by
  refine ⟨h.le, h.size, h.ne, h.al, ?_⟩
  by_cases h0 : 0 < v.cap.toNat
  · refine h.ws.same ((hs _ (by rw [block_pos h0]; exact List.mem_singleton_self _)).head ?_)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h.le
  · have := h.le
    exact fun w hw ↦ absurd hw (by rw [show l.length = 0 by omega]; exact Nat.not_lt_zero _)

/-- **One more record**, written in its place. -/
theorem Buf.push (h : Buf d v K r l) {x : α} (hlt : l.length < v.cap.toNat) (hs : ∀ i < 8 * K * v.cap.toNat, (i < 8 * K * l.length ∨ 8 * K * l.length + 8 * K ≤ i) → d'.get? (off v.ptr i) = d.get? (off v.ptr i))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off v.ptr (8 * K * l.length + 8 * j)) 8 (r x j).toNat) : Buf d' v K r (l ++ [x]) :=
  ⟨by rw [List.length_append]; exact hlt, h.size, h.ne, h.al, h.ws.push (Nat.mul_le_mul_left _ hlt) hs hn⟩

theorem Buf.head {l' : List α} (h : Buf d v K r (l ++ l')) : Buf d v K r l :=
  ⟨Nat.le_trans (by rw [List.length_append]; omega) h.le, h.size, h.ne, h.al, (h.ws.le (by rw [List.length_append, Nat.mul_add]; omega)).congr fun _ hw ↦ (recW_append hw).symm⟩

/-- **A record replaced.** -/
theorem Buf.set (h : Buf d v K r l) {x : α} {i : Nat} (hi : i < l.length) (hs : ∀ j < 8 * K * v.cap.toNat, (j < 8 * K * i ∨ 8 * K * i + 8 * K ≤ j) → d'.get? (off v.ptr j) = d.get? (off v.ptr j))
    (hn : ∀ j < K, ProverAsm.Runtime.WordAt d' (off v.ptr (8 * K * i + 8 * j)) 8 (r x j).toNat) : Buf d' v K r (l.set i x) :=
  ⟨by rw [List.length_set]; exact h.le, h.size, h.ne, h.al, h.ws.set hi (Nat.mul_le_mul_left _ h.le) hs hn⟩

theorem at_zero {p x : BitVec 64} (h : ProverAsm.Runtime.WordAt d p 8 x.toNat) : ByteWord d (p + BitVec.ofNat 64 0) 8 x := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact .of h rfl

theorem at_place {p : BitVec 64} {a o b x : Nat} (h : ProverAsm.Runtime.WordAt d (off (off p a) o) 8 x) (e : a + o = b) : ProverAsm.Runtime.WordAt d (off p b) 8 x := by
  rwa [off_off, e] at h

/-- **The records in the block that a growth gives.** -/
theorem Buf.grown (h : Buf d v K r l) {n : Nat} (hn : l.length ≤ n) (hc : l.length ≤ v'.cap.toNat) (hsz : 8 * K * v'.cap.toNat < 2 ^ 63) (hne : v'.ptr ≠ 0) (hal : v'.ptr.toNat % 8 = 0)
    (hb : BytesAt d' v'.ptr (NativeRustcX64.bytesOf d v.ptr (8 * K * n))) : Buf d' v' K r l :=
  ⟨hc, hsz, hne, hal, h.ws.grown (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn) hb⟩

end

section
variable [Host] {X : Ctx} {σ' : RtState} {m : MachineData} {own : List (BitVec 64 × Nat)} {f : Nat}

/-- The held blocks that stay. -/
theorem rest_sub {bl : List (BitVec 64 × Nat)} : ∀ x ∈ X.rest, x ∈ bl ++ X.P.tabs ++ X.pv.block 1 := fun _ h ↦ by
  rw [List.append_assoc]
  exact List.mem_append_right _ h

/-- A block of the form is none of those that stay. -/
theorem not_rest {bl : List (BitVec 64 × Nat)} (hk : KeptC X.c f σ' X.lines (bl ++ X.P.tabs ++ X.pv.block 1) m) {b : BitVec 64 × Nat} (hb : b ∈ bl) : b ∉ X.rest := fun h ↦ by
  have hn := own_nodup hk
  rw [List.append_assoc] at hn
  exact (List.nodup_append.mp hn).2.2 b hb b h rfl

theorem others_sub {l1 l2 mid : List (BitVec 64 × Nat)} : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ mid ++ l2 := fun _ h ↦ (List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

/-- A block is none of those before and after it. -/
theorem not_others {l1 l2 mid : List (BitVec 64 × Nat)} (hk : KeptC X.c f σ' X.lines (l1 ++ mid ++ l2) m) {b : BitVec 64 × Nat} (hb : b ∈ mid) : b ∉ l1 ++ l2 := fun h ↦ by
  have hn := own_nodup hk
  have h1 := List.nodup_append.mp hn
  have h2 := List.nodup_append.mp h1.1
  exact (List.mem_append.mp h).elim (fun h ↦ h2.2.2 b h b hb rfl) fun h ↦ h1.2.2 b (List.mem_append_right _ hb) b h rfl

/-- The address of a block that is not empty is not null. -/
theorem ptr_ne {s : Nat} {v : VecHdr} (hk : KeptC X.c f σ' X.lines own m) (hc : 0 < v.cap.toNat) (hb : ∀ b ∈ v.block s, b ∈ own) : v.ptr ≠ 0 :=
  (own_live hk (hb (v.ptr, s * v.cap.toNat) (by rw [block_pos hc]; exact List.mem_singleton_self _))).2.2.1

theorem Good.at (G : Good X) : TableInputAt X.c.m0.dmem X.recd X.b X.t := G.he.pre.2.2.2.2.2.2.2.1 X.i G.lt

theorem Good.mem (G : Good X) : X.t ∈ X.c.a.ts := by
  have h : X.i < X.c.a.ts.length := by rw [G.he.pre.2.2.2.2.2.1]; exact G.lt
  unfold Ctx.t
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem Good.sizes (G : Good X) : X.n = X.t.cols.length ∧ 0 < X.n ∧ X.n < 2 ^ 52 ∧ (∀ p ∈ X.t.prods, p.1 < X.n ∧ p.2.1 < X.n) ∧ X.t.prods.length < 2 ^ 32 := by
  have h1 := G.he.pre.2.2.2.2.2.2.2.2.1 _ G.mem
  have h2 := G.he.pre.2.2.2.2.2.2.2.2.2.1 _ G.mem
  have h3 := List.length_pos_iff.mpr h2.1
  exact ⟨h1.2.1, by rw [show X.n = _ from h1.2.1]; exact h3, by rw [show X.n = _ from h1.2.1]; exact h2.2, h1.2.2.2, G.he.prods _ G.mem⟩

/-- The regions of the table's input are among those that the call only reads. -/
theorem Good.region (G : Good X) {r : BitVec 64 × Nat} (h : r ∈ X.b.regions X.t) : r ∈ inputs X.c ++ consts := by
  have h1 : X.i < X.c.a.ts.length := by rw [G.he.pre.2.2.2.2.2.1]; exact G.lt
  have h2 : X.i < X.c.a.bufs.length := by rw [G.he.pre.2.2.2.2.2.2.1]; exact G.lt
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(X.b, X.t), ?_, h⟩))
  refine List.mem_iff_getElem.mpr ⟨X.i, by rw [List.length_zip]; omega, ?_⟩
  simp only [List.getElem_zip, Ctx.b, Ctx.t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]

theorem Good.recd_region (_ : Good X) : (reg X.c.m0 .rsi, 6 * tableInputBytes) ∈ inputs X.c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.head _))

/-- **The table's record**, at any state of the body. -/
theorem Good.recd_seen (G : Good X) (hk : KeptC X.c f σ' X.lines own m) : Seen X.c.S X.c.m0 m.dmem (X.recd, 96) ∧ Same X.c.m0.dmem m.dmem X.recd 96 := by
  have hi := G.lt
  obtain ⟨h1, h2⟩ := G.he.ro_seen G.H hk G.recd_region (show 0 < 576 by decide)
  exact ⟨h1.part (by show _ ≤ 6 * 96; omega) (by decide), (Same.of_range h2).part _ _ (by show _ ≤ 6 * 96; omega)⟩

/-- A number in the table's record. -/
theorem Good.recd_word (G : Good X) (hk : KeptC X.c f σ' X.lines own m) {o v : Nat} (h : UsizeAt X.c.m0.dmem (off X.recd o) v) (ho : o + 8 ≤ 96) : ByteWord m.dmem (X.recd + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v) :=
  .ofNat (word_same (wordAt_of_usizeAt h) ((G.recd_seen hk).2.part o 8 ho))

/-- **Records of the input**, at any state of the body: `l` from `p`, in a region of the input. -/
theorem Good.input {α : Type} [Inhabited α] {K : Nat} {r : α → Nat → BitVec 64} {l : List α} {p : BitVec 64} (G : Good X) (hk : KeptC X.c f σ' X.lines own m) (hr : (p, 8 * K * l.length) ∈ inputs X.c ++ consts)
    (hw : ∀ i (hi : i < l.length), ∀ j < K, ProverAsm.Runtime.WordAt X.c.m0.dmem (off p (8 * K * i + 8 * j)) 8 (r l[i] j).toNat) {i : Nat} (hi : i < l.length) (hK : 0 < K) :
    Seen X.c.S X.c.m0 m.dmem (off p (8 * K * i), 8 * K) ∧ ∀ j < K, ProverAsm.Runtime.WordAt m.dmem (off p (8 * K * i) + BitVec.ofNat 64 (8 * j)) 8 (r l[i] j).toNat := by
  have h1 : 8 * K * i + 8 * K ≤ 8 * K * l.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  obtain ⟨h2, h3⟩ := G.he.ro_seen G.H hk hr (by simp only; omega)
  refine ⟨h2.part h1 (by omega), fun j hj ↦ ?_⟩
  have e : off p (8 * K * i) + BitVec.ofNat 64 (8 * j) = off p (8 * K * i + 8 * j) := off_off ..
  rw [e]
  exact word_same (hw i hi j hj) ((Same.of_range h3).part _ _ (by omega))

/-- **Coefficient `t`**, at any state of the body. -/
theorem Good.coef (G : Good X) (hk : KeptC X.c f σ' X.lines own m) {t : Nat} (ht : t < X.n) :
    Seen X.c.S X.c.m0 m.dmem (off X.b.coeffs (24 * t), 24) ∧ ∀ j < 3, ProverAsm.Runtime.WordAt m.dmem (off X.b.coeffs (24 * t) + BitVec.ofNat 64 (8 * j)) 8 (limb X.t.coeffs[t] j).toNat := by
  refine G.input (K := 3) (r := limb) hk (G.region (.head _)) (fun i hi j hj ↦ ?_) ht (by decide)
  obtain ⟨h0, h1, h2⟩ := words_of_bytes (bytes_iff.mp G.at.1.2.2 i hi)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h1 h2
  interval_cases j
  exacts [h0, h1, h2]

/-- **Product `t`**, at any state of the body. -/
theorem Good.prod (G : Good X) (hk : KeptC X.c f σ' X.lines own m) {t : Nat} (ht : t < X.t.prods.length) :
    Seen X.c.S X.c.m0 m.dmem (off X.b.prods (40 * t), 40) ∧ ∀ j < 5, ProverAsm.Runtime.WordAt m.dmem (off X.b.prods (40 * t) + BitVec.ofNat 64 (8 * j)) 8 (edgeR X.t.prods[t] j).toNat := by
  refine G.input (K := 5) (r := edgeR) hk (G.region (.tail _ (List.mem_append_left _ (List.mem_filter.mpr ⟨.head _, decide_eq_true (show 0 < 40 * X.t.prods.length by omega)⟩)))) (fun i hi j hj ↦ ?_) ht (by decide)
  obtain ⟨ha, hb, hc⟩ := G.at.2.1.2.2 i hi
  obtain ⟨h0, h1, h2⟩ := words_of_bytes hc
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h1 h2
  have e : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)
  interval_cases j
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
    rw [e ha.1]; exact wordAt_of_usizeAt ha
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
    rw [e hb.1]; exact wordAt_of_usizeAt hb
  exacts [h0, h1, h2]

end

end

#guard_axioms Good.coef
#guard_axioms Good.prod

end ProverAsm.Bus.X64.Table.Prove.Form
