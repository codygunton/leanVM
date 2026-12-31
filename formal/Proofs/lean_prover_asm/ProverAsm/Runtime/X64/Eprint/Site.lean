module

public import ProverAsm.Runtime.X64.Eprint.MainEnds
import ProverAsm.Runtime.X64.Hrk.Steps
import ProverAsm.Heavy

/-!
# A call of `__eprint` from a function's frame

`Site` is what a caller has before it builds a message in the `L` bytes from RSP on: the runtime's state, the bytes of its frame, `stderr` free,
and the image's words. `SiteRead`: the bytes that neither the caller's frame nor `__eprint` writes.

**`Site.eprintPre`**: after a stretch that writes the frame and the return address only, the call's state is `EprintPre`, for each message whose
memory is of `SiteRead` or on the frame.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The byte `p` is data memory that is neither the runtime's, nor on the stack of a call with `S` bytes, nor in the `L` bytes from RSP on. -/
def SiteOff [Kraken.Labels] (σ : RtState) (S L : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m (S + 8) p ∧ ¬ InRange (rspOf m) L p

/-- The byte `p` is of `SiteOff` and in no static that `__eprint` writes. -/
def SiteRead [Kraken.Labels] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  SiteOff σ S L m p ∧ ¬ InRegions (eprintStatics tb) p

/-- **What a caller of `__eprint` has**, its frame the `L` bytes from RSP on, with `S` bytes of stack for `__eprint`. -/
structure Site [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (L : Nat) (m : MachineData) : Prop where
  rtp : RtPre rt (S + 8) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  room : NoWrap (rspOf m) L
  frame : ∀ o < L, (m.dmem.get? (rspOf m + BitVec.ofNat 64 o)).isSome ∧ ¬ σ.own (rspOf m + BitVec.ofNat 64 o)
  frameGot : GotApart (rspOf m) L
  free : StderrFree m.dmem
  ids : wordOf m.dmem (idCell tb) 8 = 0 → wordOf m.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64
  statics : ∀ r ∈ eprintStatics tb, NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2, SiteOff σ S L m (r.1 + BitVec.ofNat 64 i)
  apart : (eprintStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  index : NoWrap (addrOf idIndexLabel) 16 ∧ WordAt m.dmem (addrOf idIndexLabel + 8#64) 8 0 ∧ ∀ i < 16, SiteRead σ S L tb m (addrOf idIndexLabel + BitVec.ofNat 64 i)
  words : ∀ w ∈ writerWords, WordAt m.dmem w.1 8 w.2.toNat ∧ ∀ i < 8, SiteRead σ S L tb m (w.1 + BitVec.ofNat 64 i)

/-- The bytes that the caller writes for the call: its frame and the return address. -/
def SiteW (L : Nat) (m : MachineData) (p : BitVec 64) : Prop := (rspOf m).toNat - 8 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + L

end

public section

variable [Kraken.Labels] {rt : Runtime} {S L : Nat} {σ : RtState} {tb : BitVec 64} {m m1 : MachineData} {M : Message}

/-- A byte that the caller writes: of the frame, or on the stack below. -/
theorem Site.wr (h : Site rt S σ tb L m) {p : BitVec 64} (hp : SiteW L m p) : (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧
    (∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) ∧ (scratchRet m (S + 8) p ∨ InRange (rspOf m) L p) := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have h3 := h.room
  unfold NoWrap at h3
  by_cases hr : p.toNat < (rspOf m).toNat
  · have hs : scratchRet m (S + 8) p := (scratchRet_iff h1 h2).mpr (by unfold SiteW at hp; omega)
    exact ⟨stackOk_mapped h.rtp.1 hs, h.rtp.2.2.2.1 p hs, fun l hl i hi e ↦ h.rtp.2.2.2.2.2 l hl i hi (e ▸ hs), .inl hs⟩
  · have hs : InRange (rspOf m) L p := (Sym.inRange_iff (by omega)).mpr (by unfold SiteW at hp; omega)
    obtain ⟨o, ho, rfl⟩ := inRange_off hs
    exact ⟨(h.frame o ho).1, (h.frame o ho).2, fun l hl i hi e ↦ h.frameGot l hl i hi (e ▸ hs), .inr hs⟩

theorem SiteOff.not_wr (h : Site rt S σ tb L m) {p : BitVec 64} (hp : SiteOff σ S L m p) : ¬ SiteW L m p := fun hw ↦
  (h.wr hw).2.2.2.elim hp.2.2.1 hp.2.2.2

/-- **The state at the call is `EprintPre`.** -/
theorem Site.eprintPre (h : Site rt S σ tb L m) (hsp : rspOf m1 = rspOf m - 8#64) (hdf : m1.df = false) (hdi : reg m1 .rdi = M.tpl)
    (hsi : reg m1 .rsi = M.args) (hk : ∀ p, (m.dmem.get? p).isSome → (m1.dmem.get? p).isSome) (hs : SameOutside m.dmem m1.dmem (SiteW L m)) (his : M.Is m1.dmem)
    (hf : ∀ p, M.foot p → SiteRead σ S L tb m p ∨ InRange (rspOf m) L p) : EprintPre rt S σ tb M m1 := by
  have h1 := h.rtp.1.1
  have h2 := h.rtp.1.2.1
  have hs1 : (rspOf m1).toNat = (rspOf m).toNat - 8 := by rw [hsp]; exact toNat_sub_of_le (S := 8) (by omega)
  have hos : ∀ i < 8, ¬ SiteW L m (addrOf hrkOsFunctions + BitVec.ofNat 64 i) := fun i hi ↦
    ((h.statics _ (.tail _ (.tail _ (.tail _ (.head _))))).2.2 i hi).not_wr h
  have hr : Run rt σ σ (SiteW L m) m m1 := Run.of_writes ⟨h.rtp.2.1, h.rtp.2.2.1, h.rtp.2.2.2.2.1⟩ hk hs (fun p hp ↦ (h.wr hp).2.1)
    (fun p hp ↦ (h.wr hp).1) (fun l hl i hi hx ↦ (h.wr hx).2.2.1 l hl i hi rfl) (.inl fun i hi ↦ hs _ (hos i hi))
  have hpre : RtPre rt S σ m1 := hr.rtPre (j := 8) h.rtp hsp (by omega)
  have hsc : ∀ {p}, scratchRet m1 S p → scratchRet m (S + 8) p ∧ p.toNat < (rspOf m).toNat := fun {p} hp ↦ by
    rw [scratchRet_iff (by omega) (by omega), hs1] at hp
    exact ⟨(scratchRet_iff h1 h2).mpr (by omega), by omega⟩
  -- what is off the frame is as before
  have off : ∀ {p}, SiteOff σ S L m p → m1.dmem.get? p = m.dmem.get? p ∧ (m1.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m1 S p := fun {p} hp ↦ by
    have he := hs p (hp.not_wr h)
    exact ⟨he, he ▸ hp.1, hp.2.1, fun hx ↦ hp.2.2.1 (hsc hx).1⟩
  have rd : ∀ {p}, SiteRead σ S L tb m p → m1.dmem.get? p = m.dmem.get? p ∧ Unwritten σ S (eprintStatics tb) m1 p := fun hp ↦
    let ⟨h3, h4, h5, h6⟩ := off hp.1; ⟨h3, h4, h5, h6, hp.2⟩
  have stw : ∀ {r : BitVec 64 × Nat}, r ∈ eprintStatics tb → ∀ {o n v : Nat}, o + n ≤ r.2 → WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (r.1 + BitVec.ofNat 64 o) n v := fun {r} hr {o n v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [addr_add]
    exact (off ((h.statics r hr).2.2 _ (by omega))).1
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  have st8 : ∀ {a : BitVec 64}, (a, 8) ∈ eprintStatics tb → wordOf m1.dmem a 8 = wordOf m.dmem a 8 := fun ha ↦
    wordOf_congr fun i hi ↦ (off ((h.statics _ ha).2.2 i hi)).1
  refine ⟨⟨hpre, hdf, by rw [hs1]; have := h.align; omega⟩, hdi, hsi, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨fun r hr ↦ ?_, h.apart, fun r hr ↦ (h.statics r hr).2.1⟩,
    ⟨⟨fun i hi ↦ (rd (h.index.2.2 i hi)).2.1, h.index.1, fun i hi ↦ ⟨(rd (h.index.2.2 i hi)).2.2.1, (rd (h.index.2.2 i hi)).2.2.2.1⟩⟩, ?_⟩,
    ⟨fun w hw ↦ ⟨(h.words w hw).1.of_agree fun i hi ↦ (rd ((h.words w hw).2 i hi)).1, fun i hi ↦ (rd ((h.words w hw).2 i hi)).2⟩, his, fun p hp ↦ ?_⟩⟩
  · have := stw (r := (addrOf stderrLabel, 24)) (.head _) (o := 0) (n := 8) (show _ ≤ 24 by decide) (by rw [hz]; exact h.free.owner)
    rwa [hz] at this
  · exact stw (r := (addrOf stderrLabel, 24)) (.head _) (o := 8) (n := 4) (show _ ≤ 24 by decide) h.free.futex
  · exact stw (r := (addrOf stderrLabel, 24)) (.head _) (o := 12) (n := 4) (show _ ≤ 24 by decide) h.free.count
  · exact stw (r := (addrOf stderrLabel, 24)) (.head _) (o := 16) (n := 8) (show _ ≤ 24 by decide) h.free.borrow
  · rw [st8 (.tail _ (.head _)), st8 (.tail _ (.tail _ (.head _)))]
    exact h.ids
  · obtain ⟨h3, -, h4⟩ := h.statics r hr
    exact ⟨fun i hi ↦ (off (h4 i hi)).2.1, h3, fun i hi ↦ ⟨(off (h4 i hi)).2.2.1, (off (h4 i hi)).2.2.2⟩⟩
  · refine h.index.2.1.of_agree fun i hi ↦ ?_
    rw [show addrOf idIndexLabel + 8#64 + BitVec.ofNat 64 i = _ from addr_add _ _ _]
    exact (rd (h.index.2.2 (8 + i) (by omega))).1
  · rcases hf p hp with hp | hp
    · exact (rd hp).2
    · obtain ⟨o, ho, rfl⟩ := inRange_off hp
      have h3 := h.room
      unfold NoWrap at h3
      refine ⟨hk _ (h.frame o ho).1, (h.frame o ho).2, fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩
      · have := (hsc hx).2
        rw [toNat_add_of_lt (by omega)] at this
        omega
      · obtain ⟨i, hi, he⟩ := inRange_off hx
        exact ((h.statics r hr).2.2 i hi).2.2.2 (he ▸ hp)

end

#guard_axioms Site.eprintPre

end ProverAsm.Runtime.Eprint
