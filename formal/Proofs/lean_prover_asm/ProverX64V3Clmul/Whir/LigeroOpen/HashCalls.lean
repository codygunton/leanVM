module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverAsm.Contract.Commit.Merkle
import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.Fragment
import ProverAsm.Commit.X64.Merkle.Facts
import ProverAsm.Commit.X64.Merkle.EdgeA
import ProverAsm.Commit.X64.Digests
import ProverAsm.Heavy

/-!
# The walk of a function that allocates: the calls that hash

- `Tabs`: the tables that the two functions read are bytes that the function reads.
- `hash_env`: what they ask of the stack, the library, the tables and the GOT slots, for an output in a block.
- `HAt.leafHash`, `HAt.hashMany`: a call of `LeafHasher::hash` and of `hash_many_from_state_uninit`, each from a block to a block, with the cut after it.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak ProverAsm.Statement.Transcript
open ProverAsm.Contract.Commit.Merkle (absorbTables zeroStateTable)
open ProverX64V3Clmul.Whir.ChunkWalk (apart_of)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

@[expose] public section

/-- **The hashing functions' tables**, read-only bytes of the function. -/
structure Tabs [Kraken.Labels] (x : Fx) : Prop where
  rd : ∀ t ∈ absorbTables, In x.Rd (Kraken.label! t.1).toBitVec t.2.length
  dat : ∀ t ∈ absorbTables, TableDataAt x.m0.dmem t

end

public section

section
variable [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData} {Sg : Nat}

/-- A part of a block, as a callee's argument. -/
theorem Bl.buf (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) (hp : Hp x new d) {b : BitVec 64} {n : Nat} (h : Bl new b n) : BufAt d Sg b n := by
  obtain ⟨c, hc, hpt⟩ := h
  refine ⟨fun i hi ↦ (hp.byte hc (hpt.in_ hi)).1, hpt.noWrap (hp.noWrap hc), apart_of hpt.choose_spec.2.2 (by omega) fun i hi j hj e ↦ ?_⟩
  exact (hx.base_off (hp.byte hc (hpt.in_ hi)).2).1 (.inl ((hx.low hr hS).2 (by rw [e]; exact inRange_lt hj)))

/-- Bytes that are read only, as a callee's argument. -/
theorem In.buf (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) (hp : Hp x new d) {b : BitVec 64} {n : Nat} (h : In x.Rd b n) : BufAt d Sg b n := by
  refine ⟨fun i hi ↦ hp.live hx (.inl (h.2.2 i hi)), h.1, apart_of h.2.1 (by omega) fun i hi j hj e ↦ ?_⟩
  exact (hx.rd _ (h.2.2 i hi)).2 (.inl ((hx.low hr hS).2 (by rw [e]; exact inRange_lt hj)))

/-- A part of a block and bytes that are read only. -/
theorem Bl.apartRd (hx : Ok x) (hp : Hp x new d) {b b' : BitVec 64} {n n' : Nat} (h : Bl new b n) (h' : In x.Rd b' n') : Apart b n b' n' := by
  obtain ⟨c, hc, hpt⟩ := h
  exact apart_of hpt.choose_spec.2.2 h'.2.1 fun i hi j hj e ↦ (hx.base_off (hp.byte hc (hpt.in_ hi)).2).2 (by rw [e]; exact h'.2.2 j hj)

/-- **What the hashing functions ask**, for an output that is a part of a block. -/
theorem hash_env (hx : Ok x) (hT : Tabs x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) (hp : Hp x new d) {b : BitVec 64} {n : Nat} (h : Bl new b n) :
    StackOk d Sg ∧ DataRule x.rt (fun p ↦ scratchRet d Sg p ∨ InRange b n p) d ∧ TablesAt d Sg absorbTables ∧ ApartTables b n absorbTables ∧ GotAt d Sg [(b, n)] ["memset", "memcpy"] ∧
      GotAt d Sg [(b, n)] ["memcpy"] := by
  obtain ⟨⟨σ, hh⟩, hdf⟩ := id hp
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hbuf := h.buf hx hr hS hp
  have hab := fun {b' : BitVec 64} {n' : Nat} (h' : In x.Rd b' n') ↦ h.apartRd hx hp h'
  obtain ⟨c, hc, hpt⟩ := id h
  have in' : ∀ q, InRange b n q → InRange c.1 c.2 q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hq
    exact hpt.in_ hi
  have hga : ∀ y ∈ [(b, n)], NoWrap y.1 y.2 ∧ 0 < y.2 ∧ GotApart y.1 y.2 := fun y hy ↦ by
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨hbuf.2.1, hpt.choose_spec.2.2, fun l hl i hi hin ↦ hh.rtAt.2.2.2.1 c (hh.mem_live hc) l hl i hi (in' _ hin)⟩
  have g2 := (RtPre.gotAt c1 (syms := ["memcpy", "memset"]) (by decide) hga).1
  refine ⟨c1.1, .of_inv c2 c1.2.1 fun q hq ↦ hq.elim (c1.2.2.2.1 q) fun hq ↦ (hh.blk hc (in' q hq)).2, fun t ht ↦ ⟨⟨fun i hi ↦ ?_, (hT.dat t ht).2⟩, (hT.rd t ht).buf hx hr hS hp⟩, fun t ht ↦ hab (hT.rd t ht),
    ⟨fun l hl ↦ g2.1 l (by simp at hl ⊢; exact hl.symm), ?_⟩, (RtPre.gotAt c1 (syms := ["memcpy"]) (by decide) hga).1⟩
  · exact (hp.read hx ((hT.rd t ht).2.2 i hi)).trans ((hT.dat t ht).1 i hi)
  · have := List.pairwise_pair.mp g2.2
    exact List.pairwise_pair.mpr this.symm

omit [Kraken.Labels] in
/-- The bytes of a state read back. -/
theorem state_lanes {d : DataMem} {p : BitVec 64} {s : KeccakState} (h : BytesAt d p (lanesBytes s)) : lanesOf (bytesOf d p 200) = s := by
  have := ProverAsm.Commit.X64.bytesOf_of_bytesAt h
  rw [show (lanesBytes s).length = 200 from NativeProver.Transcript.length_lanesBytes s] at this
  rw [this]
  exact ProverAsm.Commit.X64.Merkle.lanesOf_lanesBytes s

end

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **A call that only writes the part `(b, n)` of a block**, from a cut that has no region of a block. -/
theorem HAt.callBlk (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {Sg : Nat} (hspec : Spec (Kraken.label! l) Pc Qc) (hPc : Pc st1.data) (hS : Sg + x.F ≤ x.S) (hs : S.reg .rsp = some (.ptr 0 0)) (hb : A.born = [])
    (hi : B.i = i) {σ : List (Nat × Sym)} (hok : callC x.F σ [] A B S [] [] = true) {b : BitVec 64} {n : Nat} (hbl : Bl new b n)
    (hQ : ∀ m', Qc st1.data m' → FrameDf Sg (InRange b n) st1.data m') {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, Qc st1.data d2 → Hp x new d2 → Same x new st.data.dmem d2.dmem (InRange b n) →
      Regs x B new (gC σ [] [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ [] [] (A.envAt k g st.data) d2) d2 ∧ P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ HAt x k B new P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm (lim := []) (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2) fun _ h ↦ absurd h List.not_mem_nil
  have hr := h.rsp hm hs
  obtain ⟨c, hc, hpt⟩ := id hbl
  have in' : ∀ q, InRange b n q → InRange c.1 c.2 q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (b, n)) hq
    exact hpt.in_ hi
  refine (h.call hx hm hpc (B := B) (Stp := fun _ ↦ False) (Pc := fun m ↦ m = st1.data) (Qc := fun m m' ↦ m = st1.data ∧ Qc m m') (fun m hm' ↦ by
      subst hm'
      exact (hspec _ hPc).mono fun _ h ↦ .inl ⟨h.1, h.2.1, rfl, h.2.2⟩) rfl hi hok (fun _ h ↦ h) h.regs (W := InRange b n) (fun q hq ↦ .inr ?_) (P' := fun new' g' d ↦ new' = new ∧ P' g' d) fun d2 hq ↦ ?_).mono
    fun st2 h2 ↦ by
      obtain ⟨new', h2⟩ := h2.resolve_right id
      obtain ⟨rfl, -⟩ := h2.p
      exact h2.imp fun h ↦ h.2
  · obtain ⟨e1, e2⟩ := hx.base_off (hp1.byte hc (in' q hq)).2
    refine ⟨fun hf ↦ e1 (.inl (hx.fr hf)), e2, fun r b' n' hr0 hb' hin ↦ ?_⟩
    rcases h.regs.get r b' n' hr0 hb' with h1 | h1
    · obtain ⟨j, hj, rfl⟩ := exists_off (b := (b', n')) hin
      exact e2 (h1.2.2.2.2 j hj)
    · rw [hb] at h1
      exact absurd h1.1 List.not_mem_nil
  · obtain ⟨⟨hso, hsv, hk⟩, hdf⟩ := hQ d2 hq.2
    have hE := Eff.pure hx hr hS hp1 (d' := d2) (W := InRange b n) (fun q hq ↦ hso q fun h ↦ hq (h.elim .inr .inl)) hk hsv hdf fun q hq ↦ .inr ⟨c, hc, in' q hq⟩
    obtain ⟨r1, r2, r3⟩ := hB d2 hq.2 hE.hp fun q hq hn ↦ (hE.same q (.inr hq) hn).trans (hs1 q hq noW)
    exact ⟨new, hE, r1, r2, fun _ ↦ ⟨rfl, r3⟩⟩

omit [Host] in
theorem bytes_same {d d' : DataMem} {b : BitVec 64} {n : Nat} (h : ∀ q, InRange b n q → d'.get? q = d.get? q) : bytesOf d' b n = bytesOf d b n :=
  List.map_congr_left fun i hi ↦ by rw [h _ (inRange_lt (List.mem_range.mp hi))]

/-- **A call of `hash_many_from_state_uninit`** from the zero state: `2 * cnt` digests at `o` of the block `(p, sz)` are hashed in pairs to `o'` of the same block. -/
theorem HAt.hashMany (h : HAt x k A new P g st) (hx : Ok x) (hT : Tabs x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call hashManySym i))
    {Sk : Nat} (hhm : HashManySpec x.rt Sk) (hS : hashManyStack Sk + x.F ≤ x.S) (hs : S.reg .rsp = some (.ptr 0 0)) (hb : A.born = []) (hi : B.i = i) {σ : List (Nat × Sym)} (hok : callC x.F σ [] A B S [] [] = true)
    {p : BitVec 64} {sz o o' cnt : Nat} (hc : (p, sz) ∈ new) (hdi : reg st1.data .rdi = p + BitVec.ofNat 64 o) (hsi : (reg st1.data .rsi).toNat = 64 * cnt) (hdx : (reg st1.data .rdx).toNat = 64)
    (hcx : reg st1.data .rcx = (Kraken.label! zeroStateTable.1).toBitVec) (hr8 : reg st1.data .r8 = p + BitVec.ofNat 64 o') (hr9 : (reg st1.data .r9).toNat = 32 * cnt) (h0 : 0 < cnt) (hoo : o + 64 * cnt ≤ o')
    (hsz : o' + 32 * cnt ≤ sz) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, BytesAt d2.dmem (p + BitVec.ofNat 64 o') (ProverAsm.Statement.Keccak.hashMany (bytesOf st.data.dmem (p + BitVec.ofNat 64 o) (64 * cnt)) 64 (Vector.replicate 25 0) cnt) → Hp x new d2 →
      Same x new st.data.dmem d2.dmem (InRange (p + BitVec.ofNat 64 o') (32 * cnt)) →
      Regs x B new (gC σ [] [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ [] [] (A.envAt k g st.data) d2) d2 ∧ P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ HAt x k B new P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm (lim := []) (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2) fun _ h ↦ absurd h List.not_mem_nil
  have hr := h.rsp hm hs
  have hbl : Bl new (p + BitVec.ofNat 64 o') (32 * cnt) := Bl.part (c := (p, sz)) hc hsz (by omega)
  have hbi : Bl new (p + BitVec.ofNat 64 o) (64 * cnt) := Bl.part (c := (p, sz)) hc (show o + 64 * cnt ≤ sz by omega) (by omega)
  obtain ⟨e1, e2, e3, e4, -, e6⟩ := hash_env hx hT hr hS hp1 hbl
  have z2 : 32 * cnt < 2 ^ 63 := by have := (hp1.size hc).2.1; have : sz < 2 ^ 63 := this; omega
  have hdiv : 32 * cnt / 32 = cnt := Nat.mul_div_cancel_left _ (by decide)
  have hsub : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht ↦ List.mem_cons_of_mem _ ht
  have hz : zeroStateTable ∈ absorbTables := List.mem_cons_self
  have hlen : zeroStateTable.2.length = 200 := List.length_replicate
  have hzt := (e3 _ hz).2
  have hza := e4 _ hz
  rw [hlen] at hzt hza
  refine h.callBlk hx hm hpc hhm ?_ hS hs hb hi hok hbl (fun m' hq ↦ ?_) fun d2 hq hp2 hs2 ↦ ?_
  · unfold HashManyPre
    simp only [hdi, hsi, hdx, hcx, hr8, hr9, hdiv]
    exact ⟨e2, e1, fun t ht ↦ e3 t (hsub t ht), by omega, z2, by omega, hbi.buf hx hr hS hp1, hzt, hbl.buf hx hr hS hp1, Part.apart (c := (p, sz)) (hp1.noWrap hc) hsz (show o + 64 * cnt ≤ sz by omega) (.inr hoo) (by omega) (by omega),
      hza, fun t ht ↦ e4 t (hsub t ht), e6⟩
  · have hq := hq.2
    simp only [hr8, hr9] at hq
    exact hq
  · refine hB d2 ?_ hp2 hs2
    have hzs : lanesOf (bytesOf st1.data.dmem (Kraken.label! zeroStateTable.1).toBitVec 200) = Vector.replicate 25 0 := state_lanes (by
      rw [ProverAsm.Commit.X64.Merkle.lanesBytes_zero]
      exact (e3 _ hz).1.1)
    have hd := hq.1
    simp only [hdi, hsi, hdx, hcx, hr8, hr9, hdiv, hzs] at hd
    rwa [bytes_same fun q hq ↦ hs1 q (.inr (.inr ⟨(p, sz), hc, by
      obtain ⟨i, hi, rfl⟩ := exists_off (b := (p + BitVec.ofNat 64 o, 64 * cnt)) hq
      have hi : i < 64 * cnt := hi
      rw [shift_add]
      exact inRange_lt (by show o + i < sz; omega)⟩)) noW] at hd

/-- **A call of `LeafHasher::hash`** with a hasher in the frame at `o`, whose rows need no larger image: `cnt` rows of `rb` bytes at the start of the block `(p', sz')`, the digests to the start of `(p, sz)`. -/
theorem HAt.leafHash (h : HAt x k A new P g st) (hx : Ok x) (hT : Tabs x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call leafHashSym i))
    {Sk : Nat} (hlh : LeafHashSpec x.rt Sk) (hS : leafHashStack Sk + x.F ≤ x.S) (hs : S.reg .rsp = some (.ptr 0 0)) (hb : A.born = []) (hi : B.i = i) {σ : List (Nat × Sym)} (hok : callC x.F σ [] A B S [] [] = true)
    {p p' : BitVec 64} {sz sz' o rb cnt im : Nat} {s : KeccakState} (h8 : 8 ≤ o) (ho : o + 224 ≤ x.F) (hc : (p, sz) ∈ new) (hc' : (p', sz') ∈ new) (hne : (p, sz) ≠ (p', sz')) (hdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 o)
    (hsi : reg st1.data .rsi = p') (hdx : (reg st1.data .rdx).toNat = cnt * rb) (hcx : reg st1.data .rcx = p) (hr8 : (reg st1.data .r8).toNat = cnt) (h0 : 0 < cnt) (hrb : 0 < rb) (hsz : 32 * cnt ≤ sz) (hsz' : cnt * rb ≤ sz')
    (hh : LeafHasherAt st1.data.dmem (g 17 + BitVec.ofNat 64 o) false rb im) (hst : BytesAt st1.data.dmem (leafStateAddr (g 17 + BitVec.ofNat 64 o) false) (lanesBytes s)) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ d2 : MachineData, BytesAt d2.dmem p (leafDigests false rb im s (bytesOf st.data.dmem p' (cnt * rb)) cnt) → Hp x new d2 → Same x new st.data.dmem d2.dmem (InRange p (32 * cnt)) →
      Regs x B new (gC σ [] [] (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ [] [] (A.envAt k g st.data) d2) d2 ∧ P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ HAt x k B new P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm (lim := []) (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2) fun _ h ↦ absurd h List.not_mem_nil
  have hr := h.rsp hm hs
  have hprod : 0 < cnt * rb := Nat.mul_pos h0 hrb
  have b1 : Part (p, sz) p (32 * cnt) := ⟨0, (BitVec.add_zero _).symm, by show 0 + _ ≤ sz; omega, by omega⟩
  have b2 : Part (p', sz') p' (cnt * rb) := ⟨0, (BitVec.add_zero _).symm, by show 0 + _ ≤ sz'; omega, hprod⟩
  have hbl : Bl new p (32 * cnt) := ⟨_, hc, b1⟩
  obtain ⟨⟨σr, hhp⟩, hdf⟩ := id hp1
  obtain ⟨f1, f2⟩ := h.frame_reg hx hhp hdf hr hS h8 ho (by decide)
  have f3 := (f2.1 _ (List.mem_singleton_self _)).1
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := hash_env hx hT hr hS hp1 hbl
  have hsub : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht ↦ List.mem_cons_of_mem _ ht
  have z1 : sz < 2 ^ 63 := (hp1.size hc).2.1
  have z2 : sz' < 2 ^ 63 := (hp1.size hc').2.1
  refine h.callBlk hx hm hpc hlh ?_ hS hs hb hi hok hbl (fun m' hq ↦ ?_) fun d2 hq hp2 hs2 ↦ ?_
  · unfold LeafHashPre
    simp only [hdi, hsi, hdx, hcx, hr8]
    refine ⟨e2, e1, fun t ht ↦ e3 t (hsub t ht), ⟨false, rb, im, hh, fun h ↦ absurd h (by decide), rfl⟩, by omega, by omega, ⟨f1, f3.1, f3.2⟩, Bl.buf hx hr hS hp1 ⟨_, hc', b2⟩, hbl.buf hx hr hS hp1, apart_of (by omega) (by decide) fun i hi j hj e ↦ ?_,
      hp1.apart hc hc' hne b1 b2, fun t ht ↦ e4 t (hsub t ht), e5⟩
    exact (hx.base_off (hp1.byte hc (b1.in_ hi)).2).1 (by rw [e]; exact (h.frame_rng hx hr hS h8 ho (inRange_lt hj)).1)
  · have hq := hq.2
    simp only [hcx, hr8] at hq
    exact hq
  · refine hB d2 ?_ hp2 hs2
    have hd := hq.1 false rb im (hdi ▸ hh)
    rw [hdi, hsi, hdx, hcx, hr8, state_lanes hst] at hd
    rwa [bytes_same fun q hq ↦ hs1 q (.inr (.inr ⟨(p', sz'), hc', Nat.lt_of_lt_of_le hq hsz'⟩)) noW] at hd

end

end

#guard_axioms HAt.leafHash
#guard_axioms HAt.hashMany

end ProverX64V3Clmul.Whir.Open.HeapWalk
