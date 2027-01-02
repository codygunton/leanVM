module

public import ProverX64V3Clmul.Whir.FillStrips.Checks
public import ProverX64V3Clmul.Whir.FillStrips.Contract
public import ProverX64V3Clmul.Whir.FnWalk.Claim
public import ProverX64V3Clmul.Whir.RunReplica.Start
public import ProverAsm.Contract.Commit.Layout

/-!
# The sparse transform's first pass: a claim at its entry

- `Fixs`, `Gj`: the bytes that a claim only reads, and its constants. `Clm`: what it finds at its entry; `Clm.cl`: that is `FnWalk.Cl`. `SrcW`: the words of its data.
- `srcAt`: the job's data in later memory. `atP`: the walk from the entry to the cut `cP`, after the prologue.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off sub64 and64 ev_ptr wordAt_of words_ok)
open ProverX64V3Clmul.Whir.RunReplica (reg_of reg_sub noOwn sCut padOf and_32 tabN tab32_words)
open ProverAsm.Statement.Commit (nttEvals nttTables UsizeAt tableBytes)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

def Fixs [Kraken.Labels] (A : FillAt) (D : FillData) (q : BitVec 64) : Prop := fillRd A D q ∨ ∃ l ∈ ["malloc", "free", "memcpy"], InRange (gotAddr l) 8 q

/-- **The constants.** -/
def Gj [Kraken.Labels] (A : FillAt) (D : FillData) : Nat → BitVec 64
  | 18 => A.env
  | 19 => A.winP
  | 20 => A.occV
  | 21 => A.nzV
  | 22 => A.lwP
  | 23 => A.ntt
  | 24 => A.ldP
  | 25 => A.rowsP
  | 26 => A.stripP
  | 27 => A.stageP
  | 28 => A.keepP
  | 29 => addrOf ".LCPI688_0"
  | 30 => addrOf ".LCPI688_6"
  | 31 => addrOf ".LCPI688_1"
  | 32 => addrOf ".LCPI688_2"
  | 33 => addrOf ".LCPI688_3"
  | 34 => addrOf ".LCPI688_4"
  | 35 => addrOf ".LCPI688_5"
  | 36 => gotAddr "malloc"
  | 37 => gotAddr "free"
  | 38 => gotAddr "memcpy"
  | 39 => A.occB
  | 40 => A.nzB
  | 41 => A.ev
  | 42 => A.tb
  | 43 => A.stage
  | 44 => BitVec.ofNat 64 D.occ.size
  | 45 => BitVec.ofNat 64 D.nz.length
  | 46 => BitVec.ofNat 64 D.dim
  | 47 => BitVec.ofNat 64 (2 ^ D.k)
  | 48 => BitVec.ofNat 64 (2 ^ D.k * 1024)
  | 49 => BitVec.ofNat 64 (nttEvals D.dim).length
  | _ => 0

/-- **What a claim finds at its entry.** -/
structure Clm [Kraken.Labels] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S : Nat) : Prop where
  inv : FillInv A D m.dmem
  gap : GotApart A.stage (24 * 2 ^ D.dim)
  got : ∀ l ∈ ["malloc", "free", "memcpy"], WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  lt : c.start < c.stop
  le : c.stop ≤ D.wins
  stk : StackOk m S
  room : 1136 ≤ S
  h16 : (rspOf m).toNat % 16 = 8
  df : m.df = false
  off : ∀ p, scratchRet m S p → ¬ (fillBytes A D p ∨ HeapGot p)
  rdi : reg m .rdi = A.env
  rsi : reg m .rsi = BitVec.ofNat 64 c.start
  rdx : reg m .rdx = BitVec.ofNat 64 c.stop

/-- What the contract lets a claim read, on the thread whose storage is at `tb`. -/
abbrev RS [Kraken.Labels] (A : FillAt) (D : FillData) (c : Claim) (ids : Prop) (tb : BitVec 64) : BitVec 64 → Prop := RdNum ids tb (RdGot (fun _ ↦ fillRd A D) c)

/-- **A segment's cut.** -/
abbrev AT [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (bs : List (BitVec 64 × Nat)) (d : DataMem) (B : Cut2)
    (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AS (L (pd b)) (Gj A D) (Fixs A D) (fillW A D c) m S k bs d B P g st

/-- **What the ghosts say of a claim**: its range. -/
structure Arg (c : Claim) (g : Nat → BitVec 64) : Prop where
  g3 : g 3 = BitVec.ofNat 64 c.stop
  g4 : g 4 = BitVec.ofNat 64 c.start

end

public section

theorem Arg.of {c : Claim} {g g' : Nat → BitVec 64} (h : Arg c g) (e : ∀ i < 50, g' i = g i) : Arg c g' := ⟨(e 3 (by decide)).trans h.g3, (e 4 (by decide)).trans h.g4⟩

theorem word_of_bytes {d : DataMem} {a : BitVec 64} {w : UInt64} (h : BytesAt d a (wordBytes w)) : WordAt d a 8 w.toNat :=
  ChunkWalk.wordAt_of_bytes (v := w.toBitVec) fun i hi ↦ by
    have hl : i < (wordBytes w).length := by rw [ChunkWalk.length_wordBytes]; exact hi
    rw [h i hl, ← ChunkWalk.wordBytes_get w hi, List.getD_eq_getElem _ _ hl]

theorem word_usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WordAt d a 8 n := by
  have := word_of_bytes h.2
  rwa [show n.toUInt64.toNat = n from Nat.mod_eq_of_lt h.1] at this

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool}

theorem fillW_stage {q : BitVec 64} (h : fillW A D c q) : InRange A.stage (24 * 2 ^ D.dim) q := h.1

/-- The sizes of the job's numbers. -/
theorem sizes (f : D.Fit) : D.wins ≤ 2 ^ 17 ∧ 2 ^ D.dim = D.wins * 1024 ∧ 10 ≤ D.dim ∧ D.dim ≤ 27 ∧ 2 ^ D.k ≤ 2 ^ 17 ∧ 0 < 2 ^ D.k := by
  have h := f.dim
  have e : D.dim = D.R + D.k + 10 := rfl
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega), by rw [e, Nat.pow_add], by omega, h, Nat.pow_le_pow_right (by decide) (by omega), Nat.two_pow_pos _⟩

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem got_mem {l : Label} (hl : l ∈ ["malloc", "free", "memcpy"]) : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem lanesN {d : DataMem} (t : TabAt d ".LCPI688_0" lanes) : NoWrap (addrOf ".LCPI688_0") 32 := by
  have h := t.2
  rw [show lanes.length = 32 by decide] at h
  have := (addrOf ".LCPI688_0").isLt
  unfold NoWrap; omega

/-- **What a claim only reads is data memory.** -/
theorem Clm.mapped (h : Clm A D c m S) : ∀ q, Fixs A D q → (m.dmem.get? q).isSome := by
  have s := h.inv.src
  have pl := h.inv.place
  have B : ∀ {b : BitVec 64} {l : List UInt8} {n : Nat}, NativeRustcX64.BytesAt m.dmem b l → l.length = n → NoWrap b n → ∀ q, InRange b n q → (m.dmem.get? q).isSome :=
    fun {b l n} hb hl hN q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
      rw [hb i (by omega)]; rfl
  have W : ∀ {b : BitVec 64} {n v : Nat}, WordAt m.dmem b n v → NoWrap b n → ∀ q, InRange b n q → (m.dmem.get? q).isSome := fun {b n v} hw hN q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
    exact hw.1 i hi
  have V : ∀ {b : BitVec 64} {n : Nat}, NoWrap b (8 * n) → (∀ i < n, ∃ v, WordAt m.dmem (b + BitVec.ofNat 64 (8 * i)) 8 v) → ∀ q, InRange b (8 * n) q →
      (m.dmem.get? q).isSome := fun {b n} hN hv q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
    obtain ⟨v, hv⟩ := hv (i / 8) (by omega)
    have := hv.1 (i % 8) (by omega)
    rwa [add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  have flat8 : ∀ xs : List K, (xs.flatMap K.toBytes).length = 8 * xs.length := fun xs ↦ by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, ChunkWalk.length_kBytes, List.length_cons]; omega
  obtain ⟨⟨⟨cap, n1, n2, n3, -⟩, ⟨n4, n5⟩⟩, ⟨cap', n6, n7, n8, -⟩, n9, n10⟩ := s.ntt
  rintro q (hq | ⟨l, hl, hq⟩)
  · rcases hq with hq | ⟨a, ha, hq⟩ | ⟨a, ha, hq⟩ | hq | hq | hq | hq | hq | hq | hq | ⟨a, ha, hq⟩
    · refine V (n := 10) pl.env (fun i hi ↦ ?_) q hq
      have : ∃ v, [A.winP, A.occV, A.nzV, A.lwP, A.ntt, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP][i]? = some v := ⟨_, List.getElem?_eq_getElem (by simpa using hi)⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨_, s.env i v hv⟩
    · have : ∃ v, (a, v) ∈ [(A.winP, 1024), (A.lwP, 10), (A.ldP, D.dim), (A.rowsP, 2 ^ D.k), (A.stripP, 16), (A.stageP, A.stage.toNat), (A.keepP, 2 ^ D.k * 1024)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1024, by simp⟩
        · exact ⟨10, by simp⟩
        · exact ⟨D.dim, by simp⟩
        · exact ⟨2 ^ D.k, by simp⟩
        · exact ⟨16, by simp⟩
        · exact ⟨A.stage.toNat, by simp⟩
        · exact ⟨2 ^ D.k * 1024, by simp⟩
      obtain ⟨v, hv⟩ := this
      exact W (s.nums _ hv) (pl.words a ha) q hq
    · obtain ⟨i, hi, rfl⟩ := byteOfRange (pl.vecs a ha) hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (s.vecs (A.occV, A.occB, D.occ.size) (by simp)).1 i hi
      · exact (s.vecs (A.nzV, A.nzB, D.nz.length) (by simp)).1 i hi
    · refine V (n := 6) pl.ntt (fun i hi ↦ ?_) q hq
      have z : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, by rw [Nat.mul_zero, z]; exact word_usize n1⟩
      · exact ⟨_, word_usize n2⟩
      · exact ⟨_, word_usize n3⟩
      · exact ⟨_, word_usize n6⟩
      · exact ⟨_, by have := word_usize n7; simp only [ProverAsm.Statement.Commit.off, add_ofNat_add] at this; exact this⟩
      · exact ⟨_, by have := word_usize n8; simp only [ProverAsm.Statement.Commit.off, add_ofNat_add] at this; exact this⟩
    · exact B s.occ (by simp) pl.occ q hq
    · refine B s.nz ?_ pl.nz q hq
      unfold nzBytes
      generalize D.nz = l
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.flatMap_cons, List.length_append, List.length_append, ih, ChunkWalk.length_wordBytes, ChunkWalk.length_eBytes, List.length_cons]; omega
    · exact B n5 (flat8 _) n4 q hq
    · have e : tableBytes * D.dim = 8 * (nttTables D.dim).length := by rw [ProverAsm.Contract.Commit.length_nttTables]; unfold tableBytes; omega
      rw [e] at hq
      exact B n10 (flat8 _) n9 q hq
    · exact B s.lanes.1 rfl (lanesN s.lanes) q hq
    · exact B s.tab.1 rfl (tabN s.tab).1 q hq
    · exact W (word_of_bytes (s.consts a ha)) (pl.consts a ha) q hq
  · exact W (h.got l hl).1 (h.got l hl).2 q hq

/-- **A claim's segments.** -/
theorem Clm.cl (h : Clm A D c m S) {ids : Prop} {tb : BitVec 64} (b : Bool) : Cl (L (pd b)) (Gj A D) (Fixs A D) (fillW A D c) (RS A D c ids tb) m S where
  stk := h.stk
  room := by have := h.room; cases b <;> exact Nat.le_trans (by decide) this
  h16 := h.h16
  f16 := by cases b <;> rfl
  df := h.df
  off := fun q hs ↦ by
    refine ⟨fun hq ↦ h.off q hs ?_, fun hq ↦ h.off q hs (.inl (.inr (fillW_stage hq)))⟩
    rcases hq with hq | ⟨l, hl, hq⟩
    · exact .inl (.inl hq)
    · exact .inr ⟨l, (got_mem hl).1, (got_mem hl).2, hq⟩
  apart := fun q hq hw ↦ by
    have hk := fillW_stage hw
    rcases hq with hq | ⟨l, hl, hq⟩
    · exact h.inv.apart q hk hq
    · obtain ⟨i, hi, rfl⟩ := byteOfRange (h.got l hl).2 hq
      exact h.gap l (got_mem hl).1 i hi hk
  fixMap := h.mapped
  con := by
    have pl := h.inv.place
    have W : ∀ a ∈ [A.winP, A.lwP, A.ldP, A.rowsP, A.stripP, A.stageP, A.keepP], Reg (Fixs A D) a 8 := fun a ha ↦
      reg_of (pl.words a ha) (by decide) fun q hq ↦ .inl (.inr (.inl ⟨a, ha, hq⟩))
    have V : ∀ a ∈ [A.occV, A.nzV], Reg (Fixs A D) a 24 := fun a ha ↦ reg_of (pl.vecs a ha) (by decide) fun q hq ↦ .inl (.inr (.inr (.inl ⟨a, ha, hq⟩)))
    have T : ∀ l ∈ ["malloc", "free", "memcpy"], Reg (Fixs A D) (gotAddr l) 8 := fun l hl ↦ reg_of (h.got l hl).2 (by decide) fun q hq ↦ .inr ⟨l, hl, hq⟩
    have C : ∀ a ∈ consts, Reg (Fixs A D) (addrOf a.1) 8 := fun a ha ↦
      reg_of (pl.consts a ha) (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, ha, hq⟩))))))))))
    intro r hr
    rw [show (L (pd b)).ro = [(18, 80), (19, 8), (20, 24), (21, 24), (22, 8), (23, 48), (24, 8), (25, 8), (26, 8), (27, 8), (28, 8), (29, 32), (30, 32), (31, 8), (32, 8),
      (33, 8), (34, 8), (35, 8), (36, 8), (37, 8), (38, 8)] from rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, (show _ < 50 by decide), ?_⟩
    · exact reg_of pl.env (by decide) fun q hq ↦ .inl (.inl hq)
    · exact W A.winP (by simp)
    · exact V A.occV (by simp)
    · exact V A.nzV (by simp)
    · exact W A.lwP (by simp)
    · exact reg_of pl.ntt (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inl hq))))
    · exact W A.ldP (by simp)
    · exact W A.rowsP (by simp)
    · exact W A.stripP (by simp)
    · exact W A.stageP (by simp)
    · exact W A.keepP (by simp)
    · exact reg_of (lanesN h.inv.src.lanes) (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
    · exact reg_of (tabN h.inv.src.tab).1 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
    · exact C (".LCPI688_1", 4) (by simp [consts])
    · exact C (".LCPI688_2", 8) (by simp [consts])
    · exact C (".LCPI688_3", 12) (by simp [consts])
    · exact C (".LCPI688_4", 63) (by simp [consts])
    · exact C (".LCPI688_5", 16) (by simp [consts])
    · exact T "malloc" (by simp)
    · exact T "free" (by simp)
    · exact T "memcpy" (by simp)
  rd := fun q hq ↦ by
    rcases hq with hq | ⟨l, hl, hq⟩
    · exact .inl (.inl (.inl hq))
    · exact .inr ⟨l, (got_mem hl).1, (got_mem hl).2, hq⟩

end

end

end ProverX64V3Clmul.Whir.FillStrips
