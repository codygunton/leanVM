module

public import ProverAsm.Bus.X64.LeaveGroups.Inv
public import ProverAsm.Commit.X64.Absorb.AS
import all ProverAsm.Contract.Bus.Lanes

/-!
# `leave_groups`: the state's bytes

`Foot`: the bytes `LayerAt` reads, the state's 104 and its buffers'; `LayerAt.frame`: the state is the same where
memory is the same on them.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Commit.X64.Absorb (usizeAt_unique)
open ProverAsm.Bus.X64.ProductsInto (flatMap_length_uniform)

@[expose] public section

/-- The bytes the state at `a`, with the buffers `b`, holds and points at. -/
def Foot (a : BitVec 64) (ly : Layer) (b : LayerBufs) (p : BitVec 64) : Prop :=
  InRange a 104 p ∨ InRange b.vp (24 * ly.values.size) p ∨ InRange b.gp (1536 * ly.groups.size) p ∨
    InRange b.op (16 * ly.ones.length) p

end

public section

/-- Byte `i` of a range is in it. -/
theorem inRange_add_lt {x : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem bytesAt_frame {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi ↦ (hs i hi).trans (h i hi)

theorem usizeAt_frame {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hs : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' a n :=
  ⟨h.1, bytesAt_frame h.2 fun i hi ↦ hs i (by
    rw [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi
    exact hi)⟩

/-- A word of the state's. -/
theorem state_word {d d' : DataMem} {a : BitVec 64} {o n : Nat} (ho : o + 8 ≤ 104) (h : UsizeAt d (off a o) n)
    (hs : ∀ i < 104, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' (off a o) n :=
  usizeAt_frame h fun i hi ↦ by rw [off, addr_add]; exact hs _ (by omega)

/-- A `Vec`'s header in the state. -/
theorem state_vec {d d' : DataMem} {a p : BitVec 64} {o n : Nat} (ho : o + 24 ≤ 104) (h : VecAt d (off a o) p n)
    (hs : ∀ i < 104, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : VecAt d' (off a o) p n := by
  obtain ⟨cap, h0, h8, h16, r⟩ := h
  refine ⟨cap, state_word (by omega) h0 hs, ?_, ?_, r⟩
  · have := state_word (o := o + 8) (by omega) (by rwa [off, off, addr_add] at h8) hs
    rwa [off, off, addr_add]
  · have := state_word (o := o + 16) (by omega) (by rwa [off, off, addr_add] at h16) hs
    rwa [off, off, addr_add]

/-- **The state across memory that is the same on its bytes.** -/
theorem LayerAt.frame {d d' : DataMem} {a : BitVec 64} {ly : Layer} {b : LayerBufs}
    (h : LayerAt d a b.vp b.vcap ly) (hb : b.At d a) (hsz : 1536 * ly.groups.size < 2 ^ 63)
    (hs : ∀ p, Foot a ly b p → d'.get? p = d.get? p) : LayerAt d' a b.vp b.vcap ly := by
  have hst : ∀ i < 104, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ (.inl (inRange_add_lt hi (by omega)))
  obtain ⟨⟨hv, hes⟩, hcap, ⟨gp, hgv, hgs⟩, ⟨op, hov, hr⟩, hlr⟩ := h
  have hgp : gp = b.gp := by
    have := usizeAt_unique (by have := hgv.choose_spec.2.1; rwa [show off (off a 24) 8 = off a 32 from addr_add a 24 8] at this) hb.2.2.2.1
    exact BitVec.eq_of_toNat_eq this
  have hop : op = b.op := by
    have := usizeAt_unique (by have := hov.choose_spec.2.1; rwa [show off (off a 72) 8 = off a 80 from addr_add a 72 8] at this) hb.2.2.2.2.2.2
    exact BitVec.eq_of_toNat_eq this
  subst hgp hop
  refine ⟨⟨by simpa [off] using state_vec (o := 0) (by omega) (by simpa [off] using hv) hst, hes.1, ?_⟩,
    by simpa [off] using state_word (o := 0) (by omega) (by simpa [off] using hcap) hst,
    ⟨b.gp, state_vec (by omega) hgv hst, fun i hi ↦ ?_⟩, ⟨b.op, state_vec (by omega) hov hst, hr.1, fun i hi ↦ ?_⟩,
    state_word (by omega) hlr hst⟩
  · have hnw := hes.1
    unfold NoWrap at hnw
    rw [Array.length_toList] at hnw
    refine bytesAt_frame hes.2 fun i hi ↦ hs _ (.inr (.inl (inRange_add_lt ?_ (by omega))))
    rw [flatMap_length_uniform E.toBytes E_toBytes_length, Array.length_toList] at hi
    exact hi
  · have hg := hgs i hi
    have hin : ∀ j < 1536, d'.get? (off b.gp (1536 * i) + BitVec.ofNat 64 j) =
        d.get? (off b.gp (1536 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [off, addr_add]
      exact hs _ (.inr (.inr (.inl (inRange_add_lt (by nlinarith) (by omega)))))
    cases hgi : ly.groups[i] with
    | none =>
      rw [hgi] at hg
      exact fun j hj ↦ (hin j hj).symm ▸ hg j hj
    | some grp =>
      rw [hgi] at hg
      intro jj
      obtain ⟨⟨x0, hb0, hr0⟩, ⟨x1, hb1, hr1⟩⟩ := hg jj
      have hl0 := regBytes_length x0.regs
      have hl1 := regBytes_length x1.regs
      have hjj := jj.isLt
      refine ⟨⟨x0, bytesAt_frame hb0 fun t ht ↦ ?_, hr0⟩, ⟨x1, bytesAt_frame hb1 fun t ht ↦ ?_, hr1⟩⟩
      · rw [off, addr_add]; exact hin _ (by omega)
      · rw [off, off, addr_add, addr_add]; exact hin _ (by omega)
  · have hnw := hr.1
    unfold NoWrap at hnw
    obtain ⟨h1, h2⟩ := hr.2 i hi
    refine ⟨usizeAt_frame h1 fun t ht ↦ ?_, usizeAt_frame h2 fun t ht ↦ ?_⟩
    · rw [off, addr_add]; exact hs _ (.inr (.inr (.inr (inRange_add_lt (by omega) (by omega)))))
    · rw [off, addr_add]; exact hs _ (.inr (.inr (.inr (inRange_add_lt (by omega) (by omega)))))

end

end ProverAsm.Bus.X64.LeaveGroups
