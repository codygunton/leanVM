module

public import ProverAsm.Whir.X64.Lift.Weights.Contract
public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Run
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Whir.X64.FoldRows.Out
public import ProverAsm.Whir.X64.FoldRows.Kit
public import ProverAsm.Whir.X64.RecDrain.Prod
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.Ranges

/-!
# The weights' job: its bytes and its regions

`Pre` is the trampoline's entry on a claim. A range is `Good` when the claim only reads it: data memory, apart from the
stack and from the result. The words of the closure's chain, the terms, the row, `gamma` and the shuffle are good, and a
cut's regions are the frame and good ranges (`RegsOk`), but for the entry written at `wr`. Such regions are fresh at
every edge (`fresh`), and a load from one reads the entry's memory (`load_good`).

`RowAt` is what the memory holds in a block: the claim's earlier blocks, and the block's first entries.
-/

namespace ProverAsm.Whir.X64.Lift.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Products (ChunksView)
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Whir.X64.FoldRows (EAt E_toBytes_length flatMap_toBytes_getElem flatMap_toBytes_length)

@[expose] public section

/-- The shuffle's address. -/
abbrev tabA [Kraken.Labels] : BitVec 64 := (Kraken.label! tabLabel).toBitVec

/-- **The trampoline's entry** on the claim `cl`, with `S` bytes of stack. -/
structure Pre [Kraken.Labels] (S : Nat) (j : Job) (cl : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = j.data
  rsi : (reg m0 .rsi).toNat = cl.start
  rdx : (reg m0 .rdx).toNat = cl.stop
  st : StackOk m0 S
  hS : frameSize ≤ S
  off : ∀ p, scratchRet m0 S p → ¬ j.J p
  inv : j.Inv m0.dmem
  df : m0.df = false
  lt : cl.start < cl.stop
  le : cl.stop ≤ j.nBlocks
  ok : j.Ok

/-- The bytes `[b, b + n)` are data memory that the claim only reads. -/
def Good (S : Nat) (j : Job) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap b n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
    ¬ scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ ¬ j.view.Dst (b + BitVec.ofNat 64 i)

/-- The bytes `[b, b + n)` are the result's. -/
def Wr (S : Nat) (j : Job) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap b n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
    ¬ scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ j.view.Dst (b + BitVec.ofNat 64 i)

/-- A cut's regions under its ghosts: the frame, good ranges, the written entry at `wr`. -/
def RegsOk (S : Nat) (j : Job) (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r b n, (c.regions g)[r]? = some (b, n) →
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 frameSize ∧ n = 112) ∨ (0 < r ∧ r ∈ c.ro ∧ Good S j m0 b n) ∨
      (r = 8 ∧ Wr S j m0 b n)

/-- The function writes nothing outside its frame and the result. -/
def NoOut : BitVec 64 → Prop := fun _ ↦ False

/-- The result's bytes, which a claim writes entry after entry. -/
def Hd (j : Job) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ ↦ j.view.Dst

/-- The bases of the regions of every cut. -/
def Bases [Kraken.Labels] (j : Job) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 17 = rspOf m0 - BitVec.ofNat 64 frameSize ∧ g 5 = j.data ∧ g 18 = tabA ∧ g 20 = j.w0 ∧ g 21 = j.v ∧ g 22 = j.c ∧
    g 23 = j.cap ∧ g 24 = j.terms

/-- **In block `t`**, its first `p` entries written: memory since the claim's blocks before `t`. -/
def RowAt (S : Nat) (j : Job) (cl : Claim) (m0 : MachineData) (t p : Nat) (d : DataMem) : Prop :=
  ∃ dt, j.view.Done j.vals m0.dmem cl (scratch m0 S) t dt ∧
    SameOutside dt d (fun q ↦ InRange (off j.dst (24 * (j.pats.length * t))) (24 * j.pats.length) q ∨ scratch m0 S q) ∧
    Kept dt d ∧ ∀ i (h : i < j.pats.length), i < p →
      EAt d (off j.dst (24 * (j.pats.length * t + i))) (claimSum j.a j.gamma j.nBlocks t j.pats[i].2)

end

public section

section
variable [Kraken.Labels] {S : Nat} {j : Job} {cl : Claim} {m0 : MachineData}

/-! ## Good ranges -/

omit [Kraken.Labels] in
theorem good_append {b : BitVec 64} {n n' : Nat} (h : Good S j m0 b n) (h' : Good S j m0 (off b n) n')
    (hnw : NoWrap b (n + n')) : Good S j m0 b (n + n') := by
  refine ⟨by have := h.1; omega, hnw, fun i hi ↦ ?_⟩
  by_cases hin : i < n
  · exact h.2.2 i hin
  · have := h'.2.2 (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

omit [Kraken.Labels] in
/-- A part of a good range. -/
theorem good_part {b : BitVec 64} {n o k : Nat} (h : Good S j m0 b n) (hk : 0 < k) (ho : o + k ≤ n) :
    Good S j m0 (off b o) k := by
  obtain ⟨-, hnw, hb⟩ := h
  unfold NoWrap at hnw
  refine ⟨hk, ?_, fun i hi ↦ ?_⟩
  · unfold NoWrap off
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega)

/-- A word of the closure's chain is good. -/
theorem word_good (h : Pre S j cl m0) {w : BitVec 64 × Nat} (hw : w ∈ j.view.words) : Good S j m0 w.1 8 := by
  obtain ⟨h1, h2, h3⟩ := h.inv.1.1 w hw
  exact ⟨by decide, h2, fun i hi ↦ ⟨h1.1 i hi, fun hs ↦ h.off _ hs (.inl (.inr ⟨w, hw, inRange_add hi⟩)), h3 i hi⟩⟩

/-- A mapped range of the bytes read is good. -/
theorem reads_good (h : Pre S j cl m0) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hm : Mapped m0.dmem b n) (hr : ∀ i < n, j.Reads (b + BitVec.ofNat 64 i)) : Good S j m0 b n :=
  ⟨hn, hnw, fun i hi ↦ ⟨hm i hi, fun hs ↦ h.off _ hs (.inr (hr i hi)), h.inv.2.2.2.2.2.2.2 _ (hr i hi)⟩⟩

omit [Kraken.Labels] in
theorem head_mem {w : BitVec 64 × Nat} (hw : w ∈ j.headWords) : w ∈ j.view.words := by
  unfold ChunksView.words
  exact List.mem_append_right _ (List.mem_append_left _ hw)

omit [Kraken.Labels] in
theorem pat_mem {i : Nat} (hi : i < j.pats.length) {w : BitVec 64 × Nat} (hw : w ∈ j.patWords i j.pats[i]) :
    w ∈ j.view.words := by
  unfold ChunksView.words
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, ?_, hw⟩))
  exact List.mem_mapIdx.mpr ⟨i, hi, rfl⟩

/-- The value of a word of the chain at the entry. -/
theorem word_at (h : Pre S j cl m0) {w : BitVec 64 × Nat} (hw : w ∈ j.view.words) : WordAt m0.dmem w.1 8 w.2 :=
  (h.inv.1.1 w hw).1

/-- The regions of every cut, but the frame, are good. -/
theorem base_good (h : Pre S j cl m0) :
    Good S j m0 j.data 8 ∧ Good S j m0 tabA 16 ∧ Good S j m0 j.w0 16 ∧ Good S j m0 j.v 24 ∧ Good S j m0 j.c 8 ∧
      Good S j m0 j.cap 24 ∧ Good S j m0 j.terms 136 := by
  obtain ⟨⟨-, -, -, -, nw0, nv⟩, hT, -, -, hb, -, htn, -⟩ := h.inv
  have hv : ∀ w ∈ [(j.data, j.w0.toNat), (off j.w0 8, j.v.toNat), (j.v, j.dst.toNat), (off j.v 8, j.pats.length),
      (off j.v 16, j.nBlocks * j.pats.length)], w ∈ j.view.words := fun w hw ↦ by
    unfold ChunksView.words
    exact List.mem_append_left _ hw
  have h3 : ∀ a : BitVec 64, NoWrap a 24 → NoWrap a 16 := fun a h' ↦ by unfold NoWrap at *; omega
  have hh : ∀ w ∈ j.headWords, Good S j m0 w.1 8 := fun w hw ↦ word_good h (head_mem hw)
  refine ⟨word_good h (hv (j.data, j.w0.toNat) (by simp)), ?_, ?_, ?_,
    hh (j.c, j.cap.toNat) (by simp [Job.headWords]), ?_, ?_⟩
  · refine reads_good h (by decide) htn (fun i hi ↦ ?_) fun i hi ↦ .inr (.inr (.inr (inRange_add hi)))
    rw [hb i (by simp [ProverAsm.Whir.X64.FoldRows.shuffleA]; omega)]
    rfl
  · exact good_append (hh (j.w0, j.c.toNat) (by simp [Job.headWords]))
      (word_good h (hv (off j.w0 8, j.v.toNat) (by simp))) nw0
  · exact good_append (n := 16) (good_append (word_good h (hv (j.v, j.dst.toNat) (by simp)))
      (word_good h (hv (off j.v 8, j.pats.length) (by simp))) (h3 _ nv))
      (word_good h (hv (off j.v 16, j.nBlocks * j.pats.length) (by simp))) nv
  · exact good_append (n := 16) (good_append (hh (j.cap, j.terms.toNat) (by simp [Job.headWords]))
      (hh (off j.cap 8, j.ap.toNat) (by simp [Job.headWords])) (h3 _ h.ok.capNw))
      (hh (off j.cap 16, j.a.length) (by simp [Job.headWords])) h.ok.capNw
  · exact reads_good h (by decide) h.ok.termsNw hT fun i hi ↦ .inl (inRange_add hi)

/-- Pattern `i`'s claims' address and number. -/
theorem pat_good (h : Pre S j cl m0) {i : Nat} (hi : i < j.pats.length) :
    Good S j m0 (off j.pp (120 * i + 32)) 16 := by
  have hn := h.ok.ppNw
  unfold NoWrap at hn
  refine good_append (n := 8) (word_good h (pat_mem hi (w := (off j.pp (120 * i + 32), j.pats[i].1.toNat))
    (by simp [Job.patWords]))) ?_ ?_
  · have := word_good h (pat_mem hi (w := (off j.pp (120 * i + 40), j.pats[i].2.length)) (by simp [Job.patWords]))
    rwa [show off (off j.pp (120 * i + 32)) 8 = off j.pp (120 * i + 40) by
      unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  · unfold NoWrap off
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

theorem claim_mem {i : Nat} (hi : i < j.pats.length) {k : Nat} (hk : k < j.pats[i].2.length) :
    (off j.pats[i].1 (8 * k), j.pats[i].2[k]) ∈ j.view.words :=
  pat_mem hi (by
    unfold Job.patWords
    exact List.mem_append_right _ (List.mem_mapIdx.mpr ⟨k, hk, rfl⟩))

omit [Kraken.Labels] in
theorem mapped_es {d : DataMem} {b : BitVec 64} {xs : List E} (h : EsAt d b xs) : Mapped d b (24 * xs.length) :=
  fun i hi ↦ by rw [h.2 i (by rw [flatMap_toBytes_length]; exact hi)]; rfl

/-- An entry of the row. -/
theorem row_good (h : Pre S j cl m0) {c : Nat} (hc : c < j.a.length) : Good S j m0 (off j.ap (24 * c)) 24 := by
  obtain ⟨-, -, ha, -⟩ := h.inv
  exact good_part (reads_good h (by omega) ha.1 (mapped_es ha) fun i hi ↦ .inr (.inl (inRange_add hi)))
    (by decide) (by omega)

/-- An entry of `gamma`. -/
theorem gamma_good (h : Pre S j cl m0) {c : Nat} (hc : c < j.gamma.length) : Good S j m0 (off j.gp (24 * c)) 24 := by
  obtain ⟨-, -, -, ha, -⟩ := h.inv
  exact good_part (reads_good h (by omega) ha.1 (mapped_es ha) fun i hi ↦ .inr (.inr (.inl (inRange_add hi))))
    (by decide) (by omega)

/-- The blocks' entries fit the address space. -/
theorem dst_nw (h : Pre S j cl m0) : j.dst.toNat + 24 * (j.nBlocks * j.pats.length) < 2 ^ 64 := h.inv.1.2.2.1

omit [Kraken.Labels] in
theorem entry_lt {t p nB nP : Nat} (ht : t < nB) (hp : p < nP) : nP * t + p + 1 ≤ nB * nP := by
  have := Nat.mul_le_mul_left nP (show t + 1 ≤ nB by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ nB] at this
  omega

/-- The entry `p` of block `t` in the result. -/
theorem entry_wr (h : Pre S j cl m0) {t p : Nat} (ht : t < j.nBlocks) (hp : p < j.pats.length) :
    Wr S j m0 (off j.dst (24 * (j.pats.length * t + p))) 24 := by
  have hn := dst_nw h
  have hle := entry_lt ht hp
  have hd : ∀ i < 24, j.view.Dst (off j.dst (24 * (j.pats.length * t + p)) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by show _ < 24 * (j.nBlocks * j.pats.length); omega)
  refine ⟨by decide, ?_, fun i hi ↦ ⟨?_, fun hs ↦ h.off _ hs (.inl (.inl (hd i hi))), hd i hi⟩⟩
  · unfold NoWrap off
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.inv.1.2.1 _ (by show _ < 24 * (j.nBlocks * j.pats.length); omega)

/-! ## The stack -/

/-- The frame's base as a number. -/
theorem frame_toNat (h : Pre S j cl m0) :
    (rspOf m0 - BitVec.ofNat 64 frameSize).toNat = (rspOf m0).toNat - 104 ∧ 104 ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := h.st.1
  have h2 := h.st.2.1
  have h3 := h.hS
  simp only [frameSize] at h3 ⊢
  exact ⟨ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), by omega, h2⟩

/-- A frame byte is the stack's. -/
theorem frame_scratch (h : Pre S j cl m0) {a : BitVec 64} (h1 : (rspOf m0).toNat - 104 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  obtain ⟨-, h3, h4⟩ := frame_toNat h
  have h5 := h.st.1
  have h6 := h.hS
  simp only [frameSize] at h6
  unfold scratchRet
  have hs := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) h5
  rw [inRange_iff (by rw [hs]; omega), hs]
  omega

theorem frame_scratch0 (h : Pre S j cl m0) {a : BitVec 64} (h1 : (rspOf m0).toNat - 104 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat) : scratch m0 S a := by
  obtain ⟨-, h3, h4⟩ := frame_toNat h
  have h5 := h.st.1
  have h6 := h.hS
  simp only [frameSize] at h6
  unfold scratch
  have hs := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) h5
  rw [inRange_iff (by rw [hs]; omega), hs]
  omega

/-- The stack's bytes are data memory. -/
theorem stack_mapped (h : Pre S j cl m0) : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 frameSize) 112 := fun i hi ↦ by
  have h5 := h.st.1
  have h6 := h.hS
  simp only [frameSize] at h6 ⊢
  have := h.st.2.2 (S - 104 + i) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 104 + i) =
    rspOf m0 - BitVec.ofNat 64 104 + BitVec.ofNat 64 i by bv_omega] at this

/-! ## Regions -/

omit [Kraken.Labels] in
theorem apart_of_disj {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n, ∀ k < n', b + BitVec.ofNat 64 i ≠ b' + BitVec.ofNat 64 k) : Apart b n b' n' := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hc
  obtain ⟨i, hi, he⟩ := addr_of_range h1 h2
  obtain ⟨k, hk, he'⟩ := addr_of_range h3 h4
  exact h i hi k hk (he.symm.trans he')

omit [Kraken.Labels] in
theorem apart_symm {b b' : BitVec 64} {n n' : Nat} (h : Apart b n b' n') : Apart b' n' b n := by
  unfold Apart at h ⊢; omega

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (h : Pre S j cl m0) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : ∀ i < n, ¬ scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 frameSize) 112 := by
  obtain ⟨h1, h2, h3⟩ := frame_toNat h
  refine apart_of_disj hn (by decide) fun i hi k hk he ↦ hb i hi ?_
  rw [he]
  have : (rspOf m0 - BitVec.ofNat 64 frameSize + BitVec.ofNat 64 k).toNat = (rspOf m0).toNat - 104 + k := by
    rw [toNat_add_ofNat _ _ (by omega), h1]
  exact frame_scratch h (by omega) (by omega)

/-- **A cut's regions do not overlap**, unless both are read only. -/
theorem regs_apart (h : Pre S j cl m0) {c : Cut2} {g : Nat → BitVec 64} (hr : RegsOk S j m0 c g) {r r' : Nat}
    {b b' : BitVec 64} {n n' : Nat} (hb : (c.regions g)[r]? = some (b, n)) (hb' : (c.regions g)[r']? = some (b', n'))
    (hne : r ≠ r') (hro : r ∉ c.ro ∨ r' ∉ c.ro) : Apart b n b' n' := by
  rcases hr r b n hb with ⟨rfl, rfl, rfl⟩ | ⟨-, hc, hg⟩ | ⟨rfl, hw⟩ <;>
    rcases hr r' b' n' hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, hc', hg'⟩ | ⟨rfl, hw'⟩
  · exact absurd rfl hne
  · exact apart_symm (apart_frame h hg'.1 fun i hi ↦ (hg'.2.2 i hi).2.1)
  · exact apart_symm (apart_frame h hw'.1 fun i hi ↦ (hw'.2.2 i hi).2.1)
  · exact apart_frame h hg.1 fun i hi ↦ (hg.2.2 i hi).2.1
  · exact hro.elim (absurd hc) (absurd hc')
  · exact apart_of_disj hg.1 hw'.1 fun i hi k hk he ↦ (hg.2.2 i hi).2.2 (he ▸ (hw'.2.2 k hk).2.2)
  · exact apart_frame h hw.1 fun i hi ↦ (hw.2.2 i hi).2.1
  · exact apart_of_disj hw.1 hg'.1 fun i hi k hk he ↦ (hg'.2.2 k hk).2.2 (he ▸ (hw.2.2 i hi).2.2)
  · exact absurd rfl hne

/-- A region is data memory at the entry and does not wrap around. -/
theorem regs_mapped (h : Pre S j cl m0) {c : Cut2} {g : Nat → BitVec 64} (hr : RegsOk S j m0 c g) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) : Mapped m0.dmem b n ∧ NoWrap b n := by
  rcases hr r b n hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, hg⟩ | ⟨rfl, hw⟩
  · obtain ⟨h1, h2, h3⟩ := frame_toNat h
    exact ⟨stack_mapped h, by unfold NoWrap; rw [h1]; omega⟩
  · exact ⟨fun i hi ↦ (hg.2.2 i hi).1, hg.2.1⟩
  · exact ⟨fun i hi ↦ (hw.2.2 i hi).1, hw.2.1⟩

/-- **Every region of a cut is fresh at an edge**, from any index on. -/
theorem fresh (h : Pre S j cl m0) {c : Cut2} {g : Nat → BitVec 64} (hr : RegsOk S j m0 c g) (hbo : c.born = [])
    {d : MachineData} (hk : Kept m0.dmem d.dmem) {p : Nat} : Fresh2 m0 d NoOut c g p := fun _ _ b n hb ↦ by
  obtain ⟨hm, hnw⟩ := regs_mapped h hr hb
  exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, fun _ _ _ hne hb2 hro ↦ regs_apart h hr hb hb2 (Ne.symm hne) hro,
    fun _ _ _ hf ↦ hf, fun hm ↦ by rw [hbo] at hm; cases hm⟩

/-- **The regions of a cut** that adds the good ranges `l` to every cut's. -/
theorem regsOk_of (h : Pre S j cl m0) {c : Cut2} {g : Nat → BitVec 64} (hb : Bases j m0 g) {l : List (Nat × Nat)}
    (hrs : c.rs = rs0 ++ l) (hro : ∀ r, 0 < r → r < 8 + l.length → r ∈ c.ro)
    (hl : ∀ q ∈ l, Good S j m0 (g q.1) q.2) : RegsOk S j m0 c g := fun r b n hr ↦ by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := base_good h
  obtain ⟨e17, e5, e18, e20, e21, e22, e23, e24⟩ := hb
  rw [Cut.regions_get, hrs] at hr
  by_cases h8 : r < 8
  · rw [List.getElem?_append_left (by simpa [rs0] using h8)] at hr
    by_cases h0 : r = 0
    · subst h0
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      exact .inl ⟨rfl, by rw [← hr.1, e17], hr.2.symm⟩
    · refine .inr (.inl ⟨by omega, hro r (by omega) (by omega), ?_⟩)
      interval_cases r <;>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq, not_true_eq_false] at hr h0 <;>
        obtain ⟨rfl, rfl⟩ := hr
      · rw [e5]; exact g1
      · rw [e18]; exact g2
      · rw [e20]; exact g3
      · rw [e21]; exact g4
      · rw [e22]; exact g5
      · rw [e23]; exact g6
      · rw [e24]; exact g7
  · rw [List.getElem?_append_right (by simpa [rs0] using h8)] at hr
    cases hq : l[r - rs0.length]? with
    | none => rw [hq] at hr; cases hr
    | some q =>
      rw [hq] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hlt := (List.getElem?_eq_some_iff.mp hq).1
      have : rs0.length = 8 := rfl
      exact .inr (.inl ⟨by omega, hro r (by omega) (by omega), hl q (List.mem_of_getElem? hq)⟩)

/-- The regions of `wr`: every cut's and the written entry. -/
theorem regsOk_wr (h : Pre S j cl m0) {c : Cut2} {g : Nat → BitVec 64} (hb : Bases j m0 g)
    (hrs : c.rs = rs0 ++ [(29, 24)]) (hro : c.ro = ro0) (hw : Wr S j m0 (g 29) 24) : RegsOk S j m0 c g := by
  have h0 := regsOk_of h (c := { c with rs := rs0 }) hb (l := []) (by simp) (fun r h1 h2 ↦ by
    simp only [List.length_nil, Nat.add_zero] at h2
    show r ∈ c.ro
    rw [hro]
    simp only [ro0, List.mem_cons, List.not_mem_nil, or_false]
    omega) (fun q hq ↦ by cases hq)
  intro r b n hr
  by_cases h8 : r < 8
  · refine h0 r b n ?_
    rw [Cut.regions_get] at hr ⊢
    rwa [hrs, List.getElem?_append_left (by simpa [rs0] using h8)] at hr
  · rw [Cut.regions_get, hrs, List.getElem?_append_right (by simpa [rs0] using h8)] at hr
    have he : r = 8 := by
      cases hq : ([(29, 24)] : List (Nat × Nat))[r - rs0.length]? with
      | none => rw [hq] at hr; cases hr
      | some q =>
        have hlt := (List.getElem?_eq_some_iff.mp hq).1
        have : rs0.length = 8 := rfl
        simp only [List.length_singleton] at hlt
        omega
    subst he
    simp only [rs0, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.sub_self,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .inr (.inr ⟨rfl, hw⟩)

end

/-! ## Loads -/

section
variable [Host] {k S : Nat} {j : Job} {cl : Claim} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A byte of the frame's dirty range. -/
theorem dirt_frame (h : Pre S j cl m0) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 frameSize)
    (hrs : c.rs[0]? = some (17, 112)) {d : MachineData} {a : BitVec 64} (ha : InLim (c.envAt k g d) dirt a) :
    (rspOf m0).toNat - 104 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨h1, h2, -⟩ := frame_toNat h
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := ha
  simp only [dirt, List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs, Option.map_some, h17] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h1] at ha1 ha2
  simp only at ha1 ha2
  omega

/-- **A good byte is as at the entry.** -/
theorem good_kept (h : Pre S j cl m0) (hA : At2 k m0 frameSize NoOut (Hd j) c P g st) (hd : c.dirty = dirt)
    (hrs : c.rs[0]? = some (17, 112)) {b : BitVec 64} {n : Nat} (hg : Good S j m0 b n) {i : Nat} (hi : i < n) :
    st.data.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := hg.2.2 i hi
  refine hA.frame _ fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · rw [hd] at hx
    obtain ⟨h4, h5⟩ := dirt_frame h (by rw [← hA.fixed.base, BitVec.add_sub_cancel]) hrs hx
    exact h2 (frame_scratch h h4 (by omega))
  · exact h3 hx
  · exact hx
  · unfold Unm at hx
    rw [Option.isNone_iff_eq_none] at hx
    rw [hx] at h1
    cases h1

/-- **A word of a good region**, as a walk loads it. -/
theorem load_good (h : Pre S j cl m0) (hA : At2 k m0 frameSize NoOut (Hd j) c P g st) (hd : c.dirty = dirt)
    (hrs : c.rs[0]? = some (17, 112)) {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hr : (c.regions g)[r]? = some (b, n)) (hg : Good S j m0 b n) (ho : o + 8 ≤ n)
    (hw : WordAt m0.dmem (off b o) 8 v) : (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v := by
  refine ProverAsm.Whir.X64.FoldRows.load_usize (n := n) hr (ProverAsm.Whir.X64.RecDrain.usizeAt_of_wordAt ?_)
  refine WordAt.of_agree hw fun i hi ↦ ?_
  have := good_kept h hA hd hrs hg (i := o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

end

end

end ProverAsm.Whir.X64.Lift.Weights
