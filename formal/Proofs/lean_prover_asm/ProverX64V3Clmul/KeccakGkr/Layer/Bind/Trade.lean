module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PsSteps
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
import ProverAsm.Heavy

/-!
# A step that gives blocks back to the runtime and takes new ones

`Trade`: the runtime goes from `σ` to `σ'`, the blocks `O` are given back and the blocks `N` are taken. It is `TrStep` without the
`ProverState`, for any blocks, so a growth of the proof and a growth of the point are both one.

- `Trade.trans`: two steps, the second giving back what the first took; `Trade.frame`: a step with more live blocks that it leaves alone;
- `Trade.safe`, `Trade.byte`: a mapped byte that is none of the runtime's and in no block given back stays so, and keeps its value off `W`;
- `Trade.quiet`: writes alone; `Trade.of_trStep`, `Trade.of_grown`: a growth of the proof, and of a `Vec` by `grow_one`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr LiveSwap Moved PsHeap BlocksLive psSize)
open ProverAsm.Transcript.X64Tier (none_of_kept)

@[expose] public section

/-- **A step that gives the blocks `O` back and takes the blocks `N`**, from the runtime at `σ` in `d` to `σ'` in `d'`; it writes `W` besides the
runtime's memory, what was unmapped and `O`. -/
structure Trade [Kraken.Labels] (rt : Runtime) (W : BitVec 64 → Prop) (O N : List Region) (σ : RtState) (d : DataMem) (σ' : RtState)
    (d' : DataMem) : Prop where
  inv : rt.Inv σ' d'
  liveApart : LiveApart σ' d'
  got : GotSlots σ' d'
  threads : SameThreads σ σ'
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions O q
  live : LiveSwap σ σ' O N
  block : ∀ q, InRegions N q → σ.own q ∨ (d.get? q).isNone ∨ InRegions O q
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions O q) d d'
  same : SameOutside d d' fun q ↦ σ.own q ∨ (d.get? q).isNone ∨ W q ∨ InRegions O q

/-- **A byte that a step leaves alone**: data memory, none of the runtime's, in no block of `O`. -/
def Firm (σ : RtState) (d : DataMem) (O : List Region) (q : BitVec 64) : Prop := (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions O q

end

public section

variable [Kraken.Labels] {rt : Runtime} {W W' : BitVec 64 → Prop} {O N N' F : List Region} {σ σ1 σ2 : RtState} {d d1 d2 : DataMem} {q : BitVec 64}

omit [Kraken.Labels] in
theorem inRegions_append {A B : List Region} : InRegions (A ++ B) q ↔ InRegions A q ∨ InRegions B q := by
  simp only [InRegions, List.mem_append, or_and_right, exists_or]

omit [Kraken.Labels] in
theorem some_of_not_none (h : ¬ (d.get? q).isNone) : (d.get? q).isSome := by
  cases hd : d.get? q with
  | none => rw [hd] at h; exact absurd rfl h
  | some v => rfl

/-- A firm byte after a step: firm for the blocks taken. -/
theorem Trade.safe (t : Trade rt W O N σ d σ1 d1) (h : Firm σ d O q) : Firm σ1 d1 N q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : ¬ (d.get? q).isNone := not_none_of_some h1
  exact ⟨t.kept q (fun hc ↦ hc.elim h2 h3) h1, fun hc ↦ (t.own q hc).elim h2 fun hc ↦ hc.elim hn h3,
    fun hc ↦ (t.block q hc).elim h2 fun hc ↦ hc.elim hn h3⟩

/-- A firm byte that the step does not write keeps its value. -/
theorem Trade.byte (t : Trade rt W O N σ d σ1 d1) (h : Firm σ d O q) (hw : ¬ W q) : d1.get? q = d.get? q :=
  t.same q fun hc ↦ hc.elim h.2.1 fun hc ↦ hc.elim (not_none_of_some h.1) fun hc ↦ hc.elim hw h.2.2

omit [Kraken.Labels] in
/-- Two regions that are apart share no byte. -/
theorem off_of_apart {a b : Region} (ha : NoWrap a.1 a.2) (hb : NoWrap b.1 b.2) (h : Apart a.1 a.2 b.1 b.2) (hp : InRange a.1 a.2 q) :
    ¬ InRange b.1 b.2 q := fun hq ↦ by
  rw [NativeRustcX64.Sym.inRange_iff ha] at hp
  rw [NativeRustcX64.Sym.inRange_iff hb] at hq
  unfold Apart at h
  omega

omit [Kraken.Labels] in
/-- The first byte of a live block that is not given back is firm. -/
theorem firm_live (hla : LiveApart σ d) (hO : ∀ b ∈ O, b ∈ σ.live) {b : Region} (hb : b ∈ σ.live) (hn : b ∉ O) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : Firm σ d O q := by
  have hl := hla.2.2 b hb
  have hq' := hq
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact ⟨hl.1 i hi, hla.1 b hb i hi, fun ⟨b', h1, h2⟩ ↦ live_not_both hla hb (hO b' h1) (fun e ↦ hn (e ▸ h1)) hq' h2⟩

/-- **Two steps, one after the other**: the second gives back what the first took. -/
theorem Trade.trans (t : Trade rt W O N σ d σ1 d1) (u : Trade rt W' N N' σ1 d1 σ2 d2) (hla : LiveApart σ d) (hO : ∀ b ∈ O, b ∈ σ.live)
    (hW : ∀ q, W' q → W q) : Trade rt W O N' σ d σ2 d2 := by
  have hnone : ∀ q, (d1.get? q).isNone → σ.own q ∨ (d.get? q).isNone ∨ InRegions O q := fun q hq ↦ by
    by_contra hc
    simp only [not_or] at hc
    have h1 : (d.get? q).isSome := some_of_not_none hc.2.1
    exact not_none_of_some (t.kept q (fun h ↦ h.elim hc.1 hc.2.2) h1) hq
  have hback : ∀ q, σ1.own q ∨ (d1.get? q).isNone ∨ InRegions N q → σ.own q ∨ (d.get? q).isNone ∨ InRegions O q := fun q hq ↦
    hq.elim (t.own q) fun hq ↦ hq.elim (hnone q) (t.block q)
  refine ⟨u.inv, u.liveApart, u.got, t.threads.trans u.threads, fun q hq ↦ hback q (u.own q hq), fun b ↦ ?_, fun q hq ↦ hback q (u.block q hq),
    fun q hq h1 ↦ ?_, fun q hq ↦ ?_⟩
  · rw [u.live b, t.live b]
    refine or_congr_left ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨.inl h, fun hN ↦ ?_⟩⟩
    have hl := (hla.2.2 b h.1).2.2.2.2.1
    exact (t.safe (firm_live hla hO h.1 h.2 (inRange_self hl))).2.2 ⟨b, hN, inRange_self hl⟩
  · simp only [not_or] at hq
    have hs := t.safe ⟨h1, hq.1, hq.2⟩
    exact u.kept q (fun hc ↦ hc.elim hs.2.1 hs.2.2) hs.1
  · simp only [not_or] at hq
    have h1 : (d.get? q).isSome := some_of_not_none hq.2.1
    have hf : Firm σ d O q := ⟨h1, hq.1, hq.2.2.2⟩
    exact (u.byte (t.safe hf) fun hc ↦ hq.2.2.1 (hW q hc)).trans (t.byte hf hq.2.2.1)

/-- **A step beside live blocks `F`** that it does not give back. -/
theorem Trade.frame (t : Trade rt W O N σ d σ1 d1) (hF : ∀ b ∈ F, b ∈ σ.live) (hn : ∀ b ∈ F, b ∉ O) : Trade rt W (O ++ F) (N ++ F) σ d σ1 d1 := by
  refine ⟨t.inv, t.liveApart, t.got, t.threads, fun q hq ↦ (t.own q hq).imp_right (.imp_right fun h ↦ inRegions_append.mpr (.inl h)), fun b ↦ ?_,
    fun q hq ↦ ?_, fun q hq h1 ↦ t.kept q (fun hc ↦ hq (hc.imp_right fun h ↦ inRegions_append.mpr (.inl h))) h1, t.same.mono fun q hq ↦
      hq.imp_right (.imp_right (.imp_right fun h ↦ inRegions_append.mpr (.inl h)))⟩
  · have h1 := t.live b
    have h2 := hF b
    have h3 := hn b
    simp only [List.mem_append]
    tauto
  · rcases inRegions_append.mp hq with hq | hq
    · exact (t.block q hq).imp_right (.imp_right fun h ↦ inRegions_append.mpr (.inl h))
    · exact .inr (.inr (inRegions_append.mpr (.inr hq)))

omit [Kraken.Labels] in
theorem inRegions_comm {A B : List Region} : InRegions (A ++ B) q ↔ InRegions (B ++ A) q := by
  rw [inRegions_append, inRegions_append, or_comm]

/-- The same step with the blocks in another order. -/
theorem Trade.swap {A B A' B' : List Region} (t : Trade rt W (A ++ B) (A' ++ B') σ d σ1 d1) : Trade rt W (B ++ A) (B' ++ A') σ d σ1 d1 := by
  refine ⟨t.inv, t.liveApart, t.got, t.threads, fun q hq ↦ (t.own q hq).imp_right (.imp_right inRegions_comm.mp), fun b ↦ ?_,
    fun q hq ↦ (t.block q (inRegions_comm.mp hq)).imp_right (.imp_right inRegions_comm.mp),
    fun q hq ↦ t.kept q fun hc ↦ hq (hc.imp_right inRegions_comm.mp), t.same.mono fun q hq ↦ hq.imp_right (.imp_right (.imp_right inRegions_comm.mp))⟩
  have h := t.live b
  simp only [List.mem_append] at h ⊢
  rw [h, or_comm (a := b ∈ A), or_comm (a := b ∈ A')]

/-- **Writes alone**, in `W`, off the runtime's memory and its GOT slots, and in the blocks `O`, which stay live. -/
theorem Trade.quiet (hinv : rt.Inv σ d) (hla : LiveApart σ d) (hgot : GotSlots σ d) (hO : ∀ b ∈ O, b ∈ σ.live) (hk : Kept d d1)
    (hs : SameOutside d d1 fun q ↦ W q ∨ InRegions O q) (hown : ∀ q, W q → ¬ σ.own q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : Trade rt W O O σ d σ d1 := by
  refine ⟨rt.inv_frame σ _ _ hinv fun q hq ↦ hs q fun hc ↦ ?_, LibcWitness.LiveApart.kept hla hk,
    LibcWitness.GotSlots.frame hgot fun l hl i hi ↦ hs _ fun hc ↦ ?_, ⟨rfl, rfl⟩, fun _ h ↦ .inl h,
    fun b ↦ ⟨fun h ↦ or_iff_not_imp_right.mpr fun hn ↦ ⟨h, hn⟩, fun h ↦ h.elim (·.1) (hO b)⟩, fun _ h ↦ .inr (.inr h), fun q _ h ↦ hk q h,
    hs.mono fun _ h ↦ .inr (.inr h)⟩
  · rcases hc with hc | ⟨b, hb, hc⟩
    · exact hown q hc hq
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hc
      exact hla.1 b (hO b hb) i hi hq
  · rcases hc with hc | ⟨b, hb, hc⟩
    · exact hg l hl i hi hc
    · exact hgot.2.1 b (hO b hb) l hl i hi hc

/-- **A region that a step leaves alone is apart from each block that it takes.** -/
theorem Trade.beside (t : Trade rt W O N σ d σ1 d1) {r b : Region} (hr : ∀ q, InRange r.1 r.2 q → Firm σ d O q) (h0 : 0 < r.2)
    (hnw : NoWrap r.1 r.2) (hb : b ∈ N) : Apart r.1 r.2 b.1 b.2 := by
  have hl := t.liveApart.2.2 b ((t.live b).mpr (.inr hb))
  exact Fragment.apart_of_disjoint h0 hl.2.2.2.2.1 hnw hl.2.1 fun q h1 h2 ↦ (t.safe (hr q h1)).2.2 ⟨b, hb, h2⟩

/-- **A step of the transcript.** -/
theorem Trade.of_trStep {ps : BitVec 64} {h : PsHeap} {pv : VecHdr} (t : ProverAsm.Contract.GrindSite.TrStep rt W ps h σ d σ1 pv d1) :
    Trade rt (fun q ↦ W q ∨ InRange ps psSize q) (h.proof.block 1) (pv.block 1) σ d σ1 d1 := by
  refine ⟨t.inv, t.liveApart, t.got, t.threads, t.own, t.live, fun q hq ↦ ?_, t.kept, t.same.mono fun q hq ↦ ?_⟩
  · rcases t.block with e | hb
    · exact .inr (.inr (e ▸ hq))
    · obtain ⟨b, h1, h2⟩ := hq
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h2
      exact hb b h1 i hi
  · rcases hq with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))

omit [Kraken.Labels] in
/-- The live blocks after a `Vec`'s block was replaced. -/
theorem liveSwap_grown {h h' : VecHdr} {size : Nat} (hd : LiveDisjoint σ) (hp : ∀ b ∈ σ.live, 0 < b.2)
    (heq : σ1.live = h'.block size ++ (h.block size).foldl List.erase σ.live) : LiveSwap σ σ1 (h.block size) (h'.block size) := by
  have hnd : σ.live.Nodup := by
    refine (List.Pairwise.and_mem.mp hd).imp fun {a b} ⟨ha, _, hab⟩ e ↦ ?_
    subst e
    have := hp a ha
    unfold Apart at hab
    omega
  intro b
  rw [heq, List.mem_append, or_comm]
  refine or_congr_left ?_
  unfold VecHdr.block
  split
  · simp
  · simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    rw [hnd.mem_erase_iff, and_comm]

end

section
variable [Kraken.Labels]
open ProverAsm.Statement.RawVec

/-- **A growth of a `Vec` by `grow_one`**, called in `m` and returned in `m'`. -/
public theorem Trade.of_grown {rt : Runtime} {S size align keep : Nat} {P : Nat → Prop} {σ : RtState} {h : VecHdr} {m m' : MachineData}
    (hla : LiveApart σ m.dmem) (hg : GrownPost size align rt S σ h P keep m m') :
    ∃ σ' h', Trade rt (fun q ↦ scratch m S q ∨ InRange (reg m .rdi) 16 q) (h.block size) (h'.block size) σ m.dmem σ' m'.dmem ∧
      RawVecAt m'.dmem (reg m .rdi) h' ∧ P h'.cap.toNat ∧ BlocksLive σ' m'.dmem (h'.block size) ∧
      BytesAt m'.dmem h'.ptr (NativeRustcX64.bytesOf m.dmem h.ptr (size * keep)) ∧ m'.df = false ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨σ', h', ⟨hsv, hinv, hla', hso, hown, hgot, hth⟩, h1, h2, -, -, h3, h4, hlv, hmv, hno, -, -, hdf⟩ := hg
  refine ⟨σ', h', ⟨hinv, hla', hgot, hth, fun q hq ↦ ?_, liveSwap_grown hla.2.1 (fun b hb ↦ (hla.2.2 b hb).2.2.2.2.1) hlv, fun q hq ↦ ?_, hsv.2,
    hso.mono fun q hq ↦ ?_⟩, h1, h2, h3, h4, hdf, hsv.1⟩
  · rcases hown q hq with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h⟩)
    · exact .inr (.inr h)
  · rcases hmv with e | hb
    · exact .inr (.inr (e ▸ hq))
    · obtain ⟨b, h1, h2⟩ := hq
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h2
      exact ((hb b h1).2.2 i hi).1
  · rcases hq with h | h | (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
