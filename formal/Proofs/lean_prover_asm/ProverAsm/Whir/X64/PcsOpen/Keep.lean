module

public import ProverAsm.Contract.Whir.PcsOpen
public import ProverAsm.Commit.X64.Rows.L0Call
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Transcript.X64Tier.Draw

/-!
# The caller's data of `pcs::open` in a later memory

`Keeps rs d d'`: the bytes of the regions `rs` that are data memory in `d` are the same in `d'`. Under it the objects that lie in `rs` are in `d'` as in `d`: the `ProverState`, the stack, the `ProverData` and the `RingSwitchOpen`.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open LeanVM.Parameters LeanVM.Protocol

@[expose] public section

/-- The bytes of the regions `rs` are kept. -/
def Keeps (rs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop := ∀ r ∈ rs, ∀ i < r.2, (d.get? (r.1 + BitVec.ofNat 64 i)).isSome → d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)

/-- The `n` bytes at `p` lie in one of the regions, if there are any. -/
def Sub (rs : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop := 0 < n → ∃ r ∈ rs, ∃ o, p = r.1 + BitVec.ofNat 64 o ∧ o + n ≤ r.2

variable {rs : List (BitVec 64 × Nat)} {d d' : DataMem}

theorem Sub.of_mem {r : BitVec 64 × Nat} (h : r ∈ rs) {o n : Nat} (ho : o + n ≤ r.2) : Sub rs (off r.1 o) n := fun _ => ⟨r, h, o, rfl, ho⟩

theorem Sub.self {p : BitVec 64} {n m : Nat} (h : (p, m) ∈ rs) (ho : n ≤ m) : Sub rs p n := fun _ => ⟨_, h, 0, (BitVec.add_zero _).symm, by simpa using ho⟩

theorem Sub.part {p : BitVec 64} {n : Nat} (h : Sub rs p n) {o m : Nat} (ho : o + m ≤ n) : Sub rs (off p o) m := fun hm => by
  obtain ⟨r, hr, o', rfl, h2⟩ := h (by omega)
  exact ⟨r, hr, o' + o, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], by omega⟩

theorem Keeps.bytes (k : Keeps rs d d') {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs) {n : Nat} (s : Sub rs p n) (hn : bs.length ≤ n) : BytesAt d' p bs := fun i hi => by
  obtain ⟨r, hr, o, rfl, h2⟩ := s (by omega)
  have hb := h i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hb ⊢
  have hb' : d.get? (r.1 + BitVec.ofNat 64 (o + i)) = some bs[i] := hb
  exact (k r hr (o + i) (by omega) (by rw [hb']; rfl)).trans hb'

theorem Keeps.usize (k : Keeps rs d d') {p : BitVec 64} {v : Nat} (h : UsizeAt d p v) (s : Sub rs p 8) : UsizeAt d' p v := ⟨h.1, k.bytes h.2 s (by rw [NativeRustc.length_wordBytes])⟩

theorem Keeps.word (k : Keeps rs d d') {p : BitVec 64} {v : Nat} (h : UsizeAt d p v) (s : Sub rs p 8) : wordOf d' p 8 = wordOf d p 8 := by
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt (k.usize h s)).2]

theorem Keeps.vec (k : Keeps rs d d') {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) (s : Sub rs a 24) : VecAt d' a p n := by
  obtain ⟨cap, h0, h8, h16, h1⟩ := h
  have s0 : Sub rs a 8 := by have := s.part (o := 0) (m := 8) (by decide); rwa [off, BitVec.add_zero] at this
  exact ⟨cap, k.usize h0 s0, k.usize h8 (s.part (by decide)), k.usize h16 (s.part (by decide)), h1⟩

/-- The buffer of a vector, `w` bytes an element, lies in `rs`, as its capacity does. -/
theorem Keeps.sub_cap {a p : BitVec 64} {n w : Nat} (h : VecAt d a p n) (s : 0 < w * wordOf d a 8 → (p, w * wordOf d a 8) ∈ rs) : Sub rs p (w * n) := fun hn => by
  obtain ⟨cap, h0, -, -, h1, -⟩ := h
  have e : wordOf d a 8 = cap := (ProverAsm.Bus.X64.wordAt_of_usizeAt h0).2
  rw [e] at s
  have hle := Nat.mul_le_mul_left w h1
  exact Sub.self (s (by omega)) hle hn

theorem Keeps.ks (k : Keeps rs d d') {p : BitVec 64} {xs : List K} (h : KsAt d p xs) (s : Sub rs p (8 * xs.length)) : KsAt d' p xs :=
  ⟨h.1, k.bytes h.2 s (Nat.le_of_eq (ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes _))⟩

theorem es_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, show x.toBytes.length = 24 from rfl, List.length_cons]; omega

theorem Keeps.es (k : Keeps rs d d') {p : BitVec 64} {xs : List E} (h : EsAt d p xs) (s : Sub rs p (24 * xs.length)) : EsAt d' p xs :=
  ⟨h.1, k.bytes h.2 s (Nat.le_of_eq (es_length _))⟩

theorem Keeps.vecBytes (k : Keeps rs d d') {a p : BitVec 64} {cap : Nat} {bs : List UInt8} (h : VecBytesAt d a p cap bs) (s : Sub rs a 24) (sb : 0 < cap → (p, cap) ∈ rs) : VecBytesAt d' a p cap bs := by
  obtain ⟨h0, h8, h16, h1, h2, h3, h4, h5⟩ := h
  have s0 : Sub rs a 8 := by have := s.part (o := 0) (m := 8) (by decide); rwa [off, BitVec.add_zero] at this
  exact ⟨k.usize h0 s0, k.usize h8 (s.part (by decide)), k.usize h16 (s.part (by decide)), h1, h2, h3, h4, k.bytes h5 (n := bs.length) (fun hn => Sub.self (sb (by omega)) h1 hn) le_rfl⟩

/-- **The `ProverState`.** -/
theorem Keeps.proverState (k : Keeps rs d d') {ps : BitVec 64} {sp : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8} {os : List (List UInt8)} {b : PsBufs} (h : ProverStateAt d ps sp proof os b) (hps : (ps, proverStateBytes) ∈ rs)
    (hb : ∀ r ∈ b.blocks, r ∈ rs) : ProverStateAt d' ps sp proof os b := by
  obtain ⟨⟨bytes, hsb, hst⟩, hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have blk : ∀ r ∈ b.proof :: (b.openings.1, 24 * b.openings.2) :: b.each, 0 < r.2 → r ∈ rs := fun r hr h0 => hb r (List.mem_filter.mpr ⟨hr, by simpa using h0⟩)
  have sub : ∀ {o n : Nat}, o + n ≤ 288 → Sub rs (off ps o) n := fun ho => Sub.of_mem hps ho
  refine ⟨⟨bytes, hsb, k.bytes hst (Sub.self (n := 240) hps (by decide)) ?_⟩, k.vecBytes hp (sub (by decide)) (fun h0 => blk _ List.mem_cons_self h0), k.usize h1 (sub (by decide)), k.usize h2 (sub (by decide)), k.usize h3 (sub (by decide)),
    h4, h5, h6, h7, h8, h9, fun i hi hi' => k.vecBytes (h10 i hi hi') (fun hn => ?_) (fun h0 => blk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) h0)⟩
  · exact Nat.le_of_eq (ProverAsm.Transcript.X64Tier.stateBytes_length hsb)
  · exact Sub.of_mem (r := (b.openings.1, 24 * b.openings.2)) (blk _ (List.mem_cons_of_mem _ List.mem_cons_self) (by show 0 < 24 * b.openings.2; omega)) (by show 24 * i + 24 ≤ 24 * b.openings.2; omega) hn

/-- **The `ProverData`**, its buffers' blocks in `rs` by their capacities. -/
theorem Keeps.proverData (k : Keeps rs d d') {p : BitVec 64} {b : DataBufs} {logN ρ : Nat} {msg : List K} (h : ProverDataAt d p b logN ρ msg) (hp : Sub rs p 168)
    (hev : 0 < 8 * wordOf d (off p 72) 8 → (b.ev, 8 * wordOf d (off p 72) 8) ∈ rs) (htb : 0 < tableBytes * wordOf d (off p 96) 8 → (b.tb, tableBytes * wordOf d (off p 96) 8) ∈ rs)
    (hnd : 0 < 32 * wordOf d (off p 120) 8 → (b.nodes, 32 * wordOf d (off p 120) 8) ∈ rs)
    (hcw : wordOf d p 8 ≠ 2 → 0 < 8 * wordOf d (off p 48) 8 → (BitVec.ofNat 64 (wordOf d (off p 56) 8), 8 * wordOf d (off p 48) 8) ∈ rs) : ProverDataAt d' p b logN ρ msg := by
  obtain ⟨⟨c1, c2, c3, deep, mg, c4, c5, c6, c7, cc⟩, ⟨⟨n1, n2⟩, n3, n4⟩, ⟨t1, t2, t3, t4⟩, hr⟩ := h
  have addr : ∀ o o', off (off p o) o' = off p (o + o') := fun o o' => by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have sub : ∀ {o n : Nat}, o + n ≤ 168 → Sub rs (off p o) n := fun ho => hp.part ho
  have s0 : Sub rs p 8 := by have := sub (o := 0) (n := 8) (by decide); rwa [off, BitVec.add_zero] at this
  have cwv : ∀ {t w : Nat} {q : BitVec 64} {xs : List K}, UsizeAt d p t → t ≠ 2 → VecKAt d (off p 48) q xs → VecKAt d' (off p 48) q xs := fun {t w q xs} ht hne hv => by
    refine ⟨k.vec hv.1 (sub (by decide)), k.ks hv.2 (Keeps.sub_cap hv.1 fun h0 => ?_)⟩
    have h := hcw (by rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt ht).2]; exact hne) h0
    obtain ⟨_, -, h8, -⟩ := hv.1
    rw [addr] at h8
    rwa [(ProverAsm.Bus.X64.wordAt_of_usizeAt h8).2, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  refine ⟨⟨k.usize c1 (sub (by decide)), k.usize c2 (sub (by decide)), k.usize c3 (sub (by decide)), deep, mg, k.usize c4 (sub (by decide)), k.usize c5 (sub (by decide)), c6, c7, ?_⟩,
    ⟨⟨k.vec n1 (sub (by decide)), k.ks n2 (Keeps.sub_cap n1 hev)⟩, ?_, k.ks n4 ?_⟩, ⟨k.vec t1 (sub (by decide)), ⟨t2.1, k.bytes t2.2 (Keeps.sub_cap t1 hnd) ?_⟩, ?_, ?_⟩, k.usize hr (sub (by decide))⟩
  · rcases cc with ⟨ht, w, hv⟩ | ⟨ht, w, xs, hv, hx⟩ | ⟨ht, nl, hn, hl⟩
    · exact .inl ⟨k.usize ht s0, w, cwv (w := 0) ht (by decide) hv⟩
    · exact .inr (.inl ⟨k.usize ht s0, w, xs, cwv (w := 0) ht (by decide) hv, hx⟩)
    · exact .inr (.inr ⟨k.usize ht s0, nl, k.usize hn (sub (by decide)), hl⟩)
  · rw [addr] at n3 ⊢
    exact k.vec n3 (sub (by decide))
  · rw [addr] at n3
    have h := Keeps.sub_cap n3 htb
    rw [ProverAsm.Contract.Commit.length_nttTables]
    rwa [show 8 * (768 * (logN - 6 + ρ)) = tableBytes * (logN - 6 + ρ) by show _ = 6144 * _; omega]
  · exact Nat.le_of_eq (ProverAsm.Commit.X64.Finish.length_flatMap_digest _)
  · rw [addr] at t3 ⊢; exact k.usize t3 (sub (by decide))
  · rw [addr] at t4 ⊢; exact k.usize t4 (sub (by decide))

/-- **The `RingSwitchOpen`.** -/
theorem Keeps.ringOpen (k : Keeps rs d d') {a : BitVec 64} {b : RingBufs} {o : Nat} {pt sl : List E} (h : RingOpenAt d a b o pt sl) (h1 : (a, ringOpenBytes) ∈ rs) (h2 : (b.claims, ringClaimBytes) ∈ rs)
    (h3 : (b.point, 24 * pt.length) ∈ rs) (h4 : (b.slices, 24 * sl.length) ∈ rs) : RingOpenAt d' a b o pt sl := by
  obtain ⟨r1, r2, ⟨r3, r4⟩, r5, r6⟩ := h
  exact ⟨k.vec r1 (Sub.self h1 (by decide)), k.usize r2 (Sub.of_mem h1 (by show 24 + 8 ≤ 32; decide)), ⟨k.vec r3 (Sub.self h2 (by decide)), k.es r4 (Sub.self h3 le_rfl)⟩, k.vec r5 (Sub.of_mem h2 (by show 24 + 24 ≤ 48; decide)), k.es r6 (Sub.self h4 le_rfl)⟩

end

end ProverAsm.Whir.X64.PcsOpen
