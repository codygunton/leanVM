module

public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Commit.X64.StandardWords
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# A write to the transcript by the body's own code

- `leaf_put`: a leaf that writes a callee's return address and ranges of regions that are not the frame.
- `sponge_put`: the transcript after a write to its sponge. `proof_put`: after 24 bytes more at the end of its proof.
- `fsAt_store`: the sponge that took a scalar, from the writes of a leaf. `limb_bytes`: the bytes of an element's limbs.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap ProverStateAt BytesVecAt FsAt psSize)
open ProverAsm.Statement.Transcript (observed stateSize)
open ProverAsm.Contract.Prove.Cut ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open ProverAsm.Mle (F192.ofE)
open NativeRustcProverX64.Transcript.Observe (stored)
open NativeRustcX64.Hasher (bytesAt_bytesOf)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

/-- The bytes of an element are those of its limbs. -/
theorem limb_bytes (x : E) {t : Nat} (ht : t < 8) :
    Sym.byteOf (F192.ofE x).c0 t = x.toBytes.getD t 0 ∧ Sym.byteOf (F192.ofE x).c1 t = x.toBytes.getD (8 + t) 0 ∧ Sym.byteOf (F192.ofE x).c2 t = x.toBytes.getD (16 + t) 0 := by
  have e : x.toBytes = (List.range 8).map (Sym.byteOf (F192.ofE x).c0) ++ (List.range 8).map (Sym.byteOf (F192.ofE x).c1) ++ (List.range 8).map (Sym.byteOf (F192.ofE x).c2) := by
    show K.toBytes (ProverAsm.FieldE.kOf (F192.ofE x).c0) ++ K.toBytes (ProverAsm.FieldE.kOf (F192.ofE x).c1) ++ K.toBytes (ProverAsm.FieldE.kOf (F192.ofE x).c2) = _
    rw [ProverAsm.Commit.X64.Standard.toBytes_kOf, ProverAsm.Commit.X64.Standard.toBytes_kOf, ProverAsm.Commit.X64.Standard.toBytes_kOf]
  rw [e]
  interval_cases t <;> exact ⟨rfl, rfl, rfl⟩

/-- **The bytes of an element**, from the words of its limbs. -/
theorem limbs_at {d : DataMem} {p : BitVec 64} {x : E} (h0 : ProverAsm.Runtime.WordAt d p 8 (F192.ofE x).c0.toNat) (h1 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 8) 8 (F192.ofE x).c1.toNat)
    (h2 : ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 16) 8 (F192.ofE x).c2.toNat) : BytesAt d p x.toBytes := fun i hi ↦ by
  have hi' : i < 24 := hi
  have key : ∀ (o t : Nat) (v : BitVec 64), ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 o) 8 v.toNat → t < 8 → d.get? (p + BitVec.ofNat 64 (o + t)) = some (Sym.byteOf v t) := fun o t v hw ht ↦ by
    have := ByteWord.of hw rfl t ht
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have gd : x.toBytes[i] = x.toBytes.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  refine Eq.trans ?_ (congrArg some gd.symm)
  rcases Nat.lt_or_ge i 8 with h | h
  · have := key 0 i _ (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0) h
    rw [Nat.zero_add] at this
    rw [this, (limb_bytes x h).1]
  rcases Nat.lt_or_ge i 16 with h' | h'
  · have := key 8 (i - 8) _ h1 (by omega)
    rwa [(limb_bytes x (by omega)).2.1, Nat.add_sub_cancel' h] at this
  · have := key 16 (i - 16) _ h2 (by omega)
    rwa [(limb_bytes x (by omega)).2.2, Nat.add_sub_cancel' h'] at this

/-- **The sponge that took a scalar**: the leaf stored the limbs, the tag and the count at the place of scalar `n` of the state at region `r`. -/
theorem fsAt_store [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo) {r sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (hsz : stateSize ≤ sz)
    {s : Sponge} {x : E} {n : Nat} (hfs : FsAt env.mem0 b s) (hc : s.pending.length = n) (hc4 : n < 4) {x0 x1 x2 : Sym} (hfw : ∀ j < 240, findWrite r j S.mem = stored (.lit (n + 1)) x0 x1 x2 n j)
    (h0 : x0.eval env = (F192.ofE x).c0) (h1 : x1.eval env = (F192.ofE x).c1) (h2 : x2.eval env = (F192.ofE x).c2) : FsAt m.dmem b (observed s x) := by
  have hSS : stateSize = 240 := rfl
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl := NativeProver.Transcript.length_stateBytes hB
  refine ⟨NativeRustcX64.bytesOf m.dmem b 240, ProverAsm.Transcript.X64Tier.stateBytes_stored (env := env) (count := .lit (n + 1)) (x0 := x0) (x1 := x1) (x2 := x2) hB hc hc4 (fun j hj ↦ ?_) rfl (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_,
    bytesAt_bytesOf fun i hi ↦ hm.kept_ro hwf _ (hwf.mapped r b sz hb i (by omega))⟩
  · rw [hm.mem r b sz hb j (by omega), NativeRustcProverX64.Transcript.Observe.getD_memByte, hfw j hj, hat j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  · rw [h0]; exact (limb_bytes x ht).1
  · rw [h1]; exact (limb_bytes x ht).2.1
  · rw [h2]; exact (limb_bytes x ht).2.2

/-- **The number of scalars that wait**, and the tag of a state with no challenge waiting, as words. -/
theorem fs_words [Kraken.Labels] {m : MachineData} {ps : BitVec 64} {s : Sponge} (h : FsAt m.dmem ps s) (hm : Mapped m.dmem ps psSize) (hg : s.ground = none) :
    ProverAsm.Runtime.WordAt m.dmem (ps + BitVec.ofNat 64 232) 8 s.pending.length ∧ ProverAsm.Runtime.WordAt m.dmem (ps + BitVec.ofNat 64 0) 8 0 := by
  let env : Env := Env.ofMachine m [(ps, psSize)] (fun _ ↦ 0) 0
  have key : ∀ (o n : Nat), o + 8 ≤ psSize → n < 2 ^ 64 → env.load 0 o 8 = BitVec.ofNat 64 n → ProverAsm.Runtime.WordAt m.dmem (ps + BitVec.ofNat 64 o) 8 n := fun o n ho hn he ↦ by
    have hw : ProverAsm.Runtime.WordAt m.dmem (ps + BitVec.ofNat 64 o) 8 (wordOf m.dmem (ps + BitVec.ofNat 64 o) 8) := ⟨fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega), rfl⟩
    have h1 : env.load 0 o 8 = BitVec.ofNat 64 (wordOf m.dmem (ps + BitVec.ofNat 64 o) 8) := LibcWitness.load_of_wordAt hw
    have h2 := congrArg BitVec.toNat (h1.symm.trans he)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8), Nat.mod_eq_of_lt hn] at h2
    exact ⟨hw.1, h2⟩
  have h4 := ProverAsm.Transcript.X64Tier.FsAt.count_le h
  exact ⟨key 232 _ (by decide) (by omega) (ProverAsm.Transcript.X64Tier.load_count (env := env) h), key 0 0 (by decide) (by decide) (ProverAsm.Transcript.X64Tier.load_tag (env := env) h hg)⟩

section
variable {σ : RtState} {d d' : DataMem} {ps : BitVec 64} {t : PsArgs} {sp sp' : Sponge} {bytes : List UInt8} {pv : VecHdr}

theorem open_in {b : BitVec 64 × Nat} (hb : b ∈ openBlocks t.heap) : b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := by
  unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb

theorem proof_in {b : BitVec 64 × Nat} (hb : b ∈ pv.block 1) : b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := by
  unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_left _ hb

/-- A part of the `ProverState` from byte `240` on. -/
theorem tail_in {a n : Nat} (h1 : 240 ≤ a) (h2 : a + n ≤ 288) {q : BitVec 64} (hq : InRange (ps + BitVec.ofNat 64 a) n q) : InRange (ps + BitVec.ofNat 64 240) 48 q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  have e : ps + BitVec.ofNat 64 a + BitVec.ofNat 64 i = ps + BitVec.ofNat 64 240 + BitVec.ofNat 64 (a - 240 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, show a + i = 240 + (a - 240 + i) by omega]
  rw [e]
  exact inRange_lt' (by omega)

/-- **The transcript after a write to its sponge.** -/
theorem sponge_put (hT : TranscriptIn σ d ps t sp bytes pv) (hg : sp'.ground = none) (hfs : FsAt d' ps sp')
    (hs : ∀ q, InRange (ps + BitVec.ofNat 64 240) 48 q ∨ InRegions ({ t.heap with proof := pv } : PsHeap).blocks q → d'.get? q = d.get? q) : TranscriptIn σ d' ps t sp' bytes pv := by
  obtain ⟨-, hP⟩ := hT
  have hso : SameOutside d d' fun q ↦ d'.get? q ≠ d.get? q := fun q hq ↦ Classical.not_not.mp hq
  refine ⟨hg, ps_put (h := { t.heap with proof := pv }) hP hfs (ProverAsm.Transcript.X64Tier.BytesVecAt.keep_rt hP.2.1 hso (fun i hi hx ↦ hx (hs _ (.inl (tail_in (a := 240) (n := 24) (by decide) (by decide) (inRange_lt' hi)))))
    fun b hb i hi hx ↦ hx (hs _ (.inr ⟨b, proof_in hb, inRange_lt' hi⟩))) (fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live hP b (open_in hb)) ?_ hP.2.2.2.2.2.2⟩
  rintro q (hq | ⟨b, hb, hq⟩)
  · exact hs q (.inl (tail_in (by decide) (by decide) hq))
  · exact hs q (.inr ⟨b, open_in hb, hq⟩)

/-- **The transcript after 24 bytes more in its proof**, in the room that its block has. -/
theorem proof_put {x : E} (hT : TranscriptIn σ d ps t sp bytes pv) (hcap : (t.proof ++ bytes).length + 24 ≤ pv.cap.toNat) (hlen : ProverAsm.Runtime.WordAt d' (ps + BitVec.ofNat 64 256) 8 ((t.proof ++ bytes).length + 24))
    (hx : BytesAt d' (pv.ptr + BitVec.ofNat 64 (t.proof ++ bytes).length) x.toBytes) (hs : ∀ q, InRange ps 256 q ∨ InRange (ps + BitVec.ofNat 64 264) 24 q ∨ InRegions (openBlocks t.heap) q → d'.get? q = d.get? q)
    (hb : ∀ i < (t.proof ++ bytes).length, d'.get? (pv.ptr + BitVec.ofNat 64 i) = d.get? (pv.ptr + BitVec.ofNat 64 i)) (hm : Mapped d' pv.ptr pv.cap.toNat) : TranscriptIn σ d' ps t sp (bytes ++ x.toBytes) pv := by
  obtain ⟨hg, hP⟩ := hT
  have hso : SameOutside d d' fun q ↦ d'.get? q ≠ d.get? q := fun q hq ↦ Classical.not_not.mp hq
  have hx24 : x.toBytes.length = 24 := rfl
  have hv := hP.2.1
  have ew : ∀ k : Nat, ps + BitVec.ofNat 64 TranscriptTier.proofOff + BitVec.ofNat 64 k = ps + BitVec.ofNat 64 (240 + k) := fun k ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hg, ps_put (h := { t.heap with proof := pv }) hP (ProverAsm.Transcript.X64Tier.FsAt.keep hP.1 hso fun i hi hx ↦ hx (hs _ (.inl (inRange_lt' (Nat.lt_trans hi (by decide)))))) ⟨⟨?_, ?_, ?_, ?_⟩, fun b hb ↦ ?_, ?_⟩
    (fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live hP b (open_in hb)) (fun q hq ↦ hs q (.inr hq)) hP.2.2.2.2.2.2⟩
  · refine word_same hv.1.1 fun i hi ↦ hs _ (.inl ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · refine word_same hv.1.2.1 fun i hi ↦ hs _ (.inl ?_)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc ps, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · rw [show ps + BitVec.ofNat 64 240 + 16#64 = ps + BitVec.ofNat 64 256 from ew 16, ← List.append_assoc, List.length_append, hx24]
    exact hlen
  · rw [← List.append_assoc, List.length_append, hx24]
    exact hcap
  · have h1 := hv.2.1 b hb
    refine ⟨h1.1, ?_, h1.2.2⟩
    unfold VecHdr.block at hb
    split at hb
    · cases hb
    · rw [List.mem_singleton.mp hb]
      simpa only [Nat.one_mul] using hm
  · rw [← List.append_assoc]
    intro i hi
    rcases Nat.lt_or_ge i (t.proof ++ bytes).length with h | h
    · rw [hb i h, hv.2.2 i h, List.getElem_append_left h]
    · have h2 : i - (t.proof ++ bytes).length < x.toBytes.length := by rw [List.length_append] at hi; omega
      have := hx _ h2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h] at this
      rw [this, List.getElem_append_right h]

end

section
variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rs : List (BitVec 64 × Nat)} {k f' : Nat} {A : Cut2} {st st' : MachineState}

/-- **A leaf that writes a callee's return address and ranges of regions off the frame** (`lim`: region, first byte, end): what the cut keeps, and the bytes that are as they were. -/
theorem leaf_put (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) {vs : List (BitVec 64)} (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : ∀ r ∈ rs, Seen c.S c.m0 st.data.dmem r) (hp : SepRo A.ro 1 rs) {lf : Leaf} (hl : lf.Holds (A.envAt k (gh c vs) st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int)))
    (ho : o + f' = depth c.m0 + 8) (hb : lf.S.reg .rbp = some (.var 18)) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S ((0, 0, 8) :: lim) = true)
    (hlim : ∀ p ∈ lim, p.1 ≠ 0 ∧ ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions (ownWrites c) q ∨ InRegions own q) :
    KeptC c f' σ' lines own st'.data ∧ reg st'.data .rbp = reg st.data .rbp ∧ FrSame c.m0 [] st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ lim, ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr hp hl hsp ho hw fun p hm ↦ (List.mem_cons.mp hm).elim (fun e ↦ e ▸ .inl ⟨rfl, Nat.le_add_left _ _⟩) fun hm ↦ .inr (hlim p hm)
  refine ⟨h1, (tmpl_reg hl hb).trans hbp.symm, fun i hi _ ↦ h2 i hi fun r hm ↦ ?_, fun q hq hx ↦ h3 q hq fun p hm hne ↦ (List.mem_cons.mp hm).elim (fun e ↦ absurd (congrArg Prod.fst e) hne) (hx p)⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hp, h0⟩ := List.mem_filter.mp hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact .inr (Nat.zero_le _)
  · exact absurd (beq_iff_eq.mp h0) (hlim p hp).1

end

end

#guard_axioms proof_put
#guard_axioms leaf_put

end ProverAsm.Bus.X64.Table.Prove
