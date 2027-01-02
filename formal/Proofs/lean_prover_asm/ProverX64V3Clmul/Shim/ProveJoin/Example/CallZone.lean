import ProverX64V3Clmul.Shim.ProveJoin.Closed
import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Shim.InputTarget
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# A call of Prove or Execute, written into a free part of a process's memory (x86-64)

The caller writes its input, the output's struct and the return address between two calls. `callMem` is its memory after that, for each input whose records are small (`Small`).

- **`raw_at`**: the records spell the input there, as the C structs lay them out.
- **`Base`**: a state of the process, between two calls, whose free part has room for a call.
- **`between_base`**, **`properProve_base`**, **`proper_base`**: from such a state the caller's step is one that the end statements allow, and the call after it is a proper one of Prove, and of Execute. The C library's model may be another one
  after the step (`rt'`), so that it can also own bytes that no process has.

Everything lies below `0x40001000`: the input from `0x31000000` on, the buffer at `0x3A000000`, the output's struct at `0x3F000000`, and up to 8 MiB of stack below `0x40000008`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model (Shim.Header Shim.Contents)
open Deployment.C11.Target (RawAt wordArrayAt)

/-! ## The records -/

/-- Where the input starts. -/
def inAt : Nat := 0x31000000
/-- The buffer. -/
def bufAt : Nat := 0x3A000000
/-- The output's struct. -/
def outAt : Nat := 0x3F000000

/-- The byte `j` of the words `ws`, which the bytes `bs` follow. -/
def recByte (ws : List Nat) (bs : List UInt8) (j : Nat) : UInt8 :=
  if j < 8 * ws.length then UInt8.ofNat (ws.getD (j / 8) 0 / 256 ^ (j % 8) % 256) else bs.getD (j - 8 * ws.length) 0

/-- The address of the record word `o`. -/
def ptr (o : Nat) : Nat := inAt + 8 * o

section
variable (x : Input) (A : Areas)

/-- The words of the input's areas, one area after the other. -/
def bodyWords : List Nat :=
  A.instructions.flatten ++ (A.hints.flatten ++ ((A.armSizes.map fun a ↦ [a]).flatten ++ (((A.names.map (·.toUTF8.size)).map fun a ↦ [a]).flatten ++ ((A.streams.map fun a ↦ [a.1, a.2]).flatten ++
    ((A.entries.map fun a ↦ [a]).flatten ++ (A.values.map limbWords).flatten)))))

/-- The words before the hints, the sizes, the names' lengths, the streams, the entries, the values and the names' bytes. -/
def offs : List Nat :=
  [24 + A.instructions.flatten.length, A.hints.flatten.length, (A.armSizes.map fun a ↦ [a]).flatten.length, ((A.names.map (·.toUTF8.size)).map fun a ↦ [a]).flatten.length,
    (A.streams.map fun a ↦ [a.1, a.2]).flatten.length, (A.entries.map fun a ↦ [a]).flatten.length, (A.values.map limbWords).flatten.length]

/-- The word at which the area `k` starts, after the header's 24 words. -/
def off (k : Nat) : Nat := ((offs A).take k).sum

/-- The header. -/
def header : ProverAsm.Model.Shim.Header :=
  .ofInput x A (ptr 24) (ptr (off A 1)) (ptr (off A 2)) (ptr (off A 7)) (ptr (off A 3)) (ptr (off A 4)) (ptr (off A 5)) (ptr (off A 6))

/-- Its words. -/
def headWords : List Nat :=
  [(header x A).instructions, (header x A).instructionCount, (header x A).hints, (header x A).hintCount, (header x A).armSizes, (header x A).armSizeCount, (header x A).nameBytes, (header x A).nameByteCount,
    (header x A).nameLengths, (header x A).nameCount, (header x A).streams, (header x A).streamCount, (header x A).entries, (header x A).entryCount, (header x A).values, (header x A).valueCount, (header x A).mainFrame] ++
      (header x A).publicInput ++ [(header x A).logInvRate]

/-- All words of the input. -/
def allWords : List Nat := headWords x A ++ bodyWords A

/-- The bytes of the input. -/
def recSize : Nat := 8 * (allWords x A).length + (nameBytes A.names).length

/-- **The records `A` spell the input `x`, and are small.** Each clause but the first is a check of numbers. -/
structure Small : Prop where
  encodes : Encodes x A
  frame : x.adv.mainFrame < 2 ^ 32
  rate : x.rho < 2 ^ 32
  counts : A.instructions.length < 2 ^ 32 ∧ A.hints.length < 2 ^ 32 ∧ A.armSizes.length < 2 ^ 32 ∧ (nameBytes A.names).length < 2 ^ 32 ∧ A.names.length < 2 ^ 32 ∧ A.streams.length < 2 ^ 32 ∧
    A.entries.length < 2 ^ 32 ∧ A.values.length < 2 ^ 32
  size : 8 * (24 + (bodyWords A).length) + (nameBytes A.names).length ≤ 0x8000000
  words : ∀ w ∈ bodyWords A, w < 2 ^ 64
  widths : (∀ r ∈ A.instructions, r.length = 12) ∧ ∀ r ∈ A.hints, r.length = 11

end

variable {x : Input} {A : Areas}

theorem head_length : (headWords x A).length = 24 := rfl

theorem body_length : 24 + (bodyWords A).length = off A 7 := by
  simp only [bodyWords, off, offs, List.take, List.sum_cons, List.sum_nil, List.length_append]
  omega

theorem recSize_eq : recSize x A = 8 * off A 7 + (nameBytes A.names).length := by
  unfold recSize allWords
  rw [List.length_append, head_length, body_length]

theorem off_le {k : Nat} (h : k ≤ 7) : off A k ≤ off A 7 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [off, offs, List.take, List.sum_cons, List.sum_nil] <;> omega

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable {R : BitVec 64 → Prop} {d : DataMem} {ws : List Nat} {bs : List UInt8} {a : Nat}

/-- **Words of the records**, from their bytes. -/
theorem words_rec (hd : ∀ j < 8 * ws.length, d.get? (BitVec.ofNat 64 (a + j)) = some (recByte ws bs j)) (hR : ∀ j < 8 * ws.length, R (BitVec.ofNat 64 (a + j)))
    (hl : a + 8 * ws.length < 2 ^ 63) {u v w : List Nat} (e : ws = u ++ (v ++ w)) (hw : ∀ b ∈ v, b < 2 ^ 64) : WordsAt R d (BitVec.ofNat 64 (a + 8 * u.length)) v := by
  have hlen : ws.length = u.length + (v.length + w.length) := by rw [e, List.length_append, List.length_append]
  have ea : ∀ i k, at' (BitVec.ofNat 64 (a + 8 * u.length)) (8 * i) + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + (8 * (u.length + i) + k)) := fun i k ↦ by
    unfold at'
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have h8 : ∀ {v k : Nat}, k < (leBytes 8 v).length → k < 8 := fun h ↦ by simpa [leBytes] using h
  refine ⟨by rw [ofNat_toNat (by omega)]; omega, fun i hi ↦ ⟨Nat.lt_of_lt_of_le (hw _ (List.getElem_mem hi)) (by decide), fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · have hk := h8 hk
    rw [ea, hd _ (by omega)]
    have hv : ws.getD (u.length + i) 0 = v[i] := by
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      rfl
    unfold recByte
    rw [ite_eq_left (by omega), show (8 * (u.length + i) + k) / 8 = u.length + i by omega, show (8 * (u.length + i) + k) % 8 = k by omega, hv]
    simp [leBytes]
  · have hk := h8 hk
    show R (at' (BitVec.ofNat 64 (a + 8 * u.length)) (8 * i) + BitVec.ofNat 64 k)
    rw [ea]
    exact hR _ (by omega)

/-- **The bytes after the words.** -/
theorem bytes_rec (hd : ∀ j < 8 * ws.length + bs.length, d.get? (BitVec.ofNat 64 (a + j)) = some (recByte ws bs j)) (hR : ∀ j < 8 * ws.length + bs.length, R (BitVec.ofNat 64 (a + j))) :
    BytesIn R d (BitVec.ofNat 64 (a + 8 * ws.length)) bs := by
  have ea : ∀ k, BitVec.ofNat 64 (a + 8 * ws.length) + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + (8 * ws.length + k)) := fun k ↦ by
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [ea, hd _ (by omega)]
    unfold recByte
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  · show R (BitVec.ofNat 64 (a + 8 * ws.length) + BitVec.ofNat 64 k)
    rw [ea]
    exact hR _ (by omega)

/-- **The records are in memory**, where the memory has their bytes from `inAt` on. -/
theorem raw_at (h : Small x A) {m : MachineData} (hd : ∀ j < recSize x A, m.dmem.get? (BitVec.ofNat 64 (inAt + j)) = some (recByte (allWords x A) (nameBytes A.names) j))
    (hR : ∀ j < recSize x A, R (BitVec.ofNat 64 (inAt + j))) : RawAt R m (BitVec.ofNat 64 inAt) (header x A) (ProverAsm.Model.Shim.Contents.ofAreas A) := by
  have hs := h.size
  rw [body_length] at hs
  have hsz : recSize x A = 8 * (allWords x A).length + (nameBytes A.names).length := rfl
  have hsz' := recSize_eq (x := x) (A := A)
  have hI : inAt = 0x31000000 := rfl
  have W : ∀ {u v w : List Nat}, allWords x A = u ++ (v ++ w) → (∀ b ∈ v, b < 2 ^ 64) → WordsAt R m.dmem (BitVec.ofNat 64 (inAt + 8 * u.length)) v := fun e hw ↦
    words_rec (fun j hj ↦ hd j (by omega)) (fun j hj ↦ hR j (by omega)) (by omega) e hw
  have al : ∀ o, ptr o ≠ 0 ∧ ptr o % 8 = 0 := fun o ↦ by
    unfold ptr
    omega
  have pl : ∀ k ≤ 7, ptr (off A k) < 2 ^ 64 := fun k hk ↦ by
    have := off_le (A := A) hk
    unfold ptr
    omega
  have body : ∀ {u v w : List Nat}, bodyWords A = u ++ (v ++ w) → ∀ o, o = 24 + u.length → WordsAt R m.dmem (BitVec.ofNat 64 (ptr o)) v := fun {u v w} e o ho ↦ by
    subst ho
    have := W (u := headWords x A ++ u) (v := v) (w := w) (by rw [List.append_assoc, ← e]; rfl) fun b hb ↦ h.words b (by rw [e]; simp [hb])
    rwa [List.length_append, head_length] at this
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h.counts
  refine ⟨by decide, by decide, rfl, ?_, ⟨rfl, h.widths.1, fun _ ↦ ⟨(al 24).1, (al 24).2, body (u := []) rfl _ rfl⟩⟩,
    ⟨rfl, h.widths.2, fun _ ↦ ⟨(al _).1, (al _).2, body (u := A.instructions.flatten) rfl _ ?_⟩⟩,
    ⟨List.length_map _, fun r hr ↦ ?_, fun _ ↦ ⟨(al _).1, (al _).2, body (u := A.instructions.flatten ++ A.hints.flatten) (by simp only [bodyWords, List.append_assoc]; rfl) _ ?_⟩⟩, rfl, fun _ ↦ ⟨(al _).1, ?_, ?_⟩,
    ⟨(List.length_map _).trans (List.length_map _), fun r hr ↦ ?_, fun _ ↦ ⟨(al _).1, (al _).2, body (u := A.instructions.flatten ++ (A.hints.flatten ++ (A.armSizes.map fun a ↦ [a]).flatten)) (by simp only [bodyWords, List.append_assoc]; rfl) _ ?_⟩⟩,
    ⟨List.length_map _, fun r hr ↦ ?_, fun _ ↦ ⟨(al _).1, (al _).2, body (u := A.instructions.flatten ++ (A.hints.flatten ++ ((A.armSizes.map fun a ↦ [a]).flatten ++ ((A.names.map (·.toUTF8.size)).map fun a ↦ [a]).flatten)))
      (by simp only [bodyWords, List.append_assoc]; rfl) _ ?_⟩⟩,
    ⟨List.length_map _, fun r hr ↦ ?_, fun _ ↦ ⟨(al _).1, (al _).2, body (u := A.instructions.flatten ++ (A.hints.flatten ++ ((A.armSizes.map fun a ↦ [a]).flatten ++ (((A.names.map (·.toUTF8.size)).map fun a ↦ [a]).flatten ++
      (A.streams.map fun a ↦ [a.1, a.2]).flatten)))) (by simp only [bodyWords, List.append_assoc]; rfl) _ ?_⟩⟩,
    ⟨List.length_map _, fun r hr ↦ ?_, fun _ ↦ ⟨(al _).1, (al _).2, body (w := []) (u := A.instructions.flatten ++ (A.hints.flatten ++ ((A.armSizes.map fun a ↦ [a]).flatten ++ (((A.names.map (·.toUTF8.size)).map fun a ↦ [a]).flatten ++
      ((A.streams.map fun a ↦ [a.1, a.2]).flatten ++ (A.entries.map fun a ↦ [a]).flatten))))) (by simp only [bodyWords, List.append_assoc, List.append_nil]; rfl) _ ?_⟩⟩⟩
  · refine W (u := []) (w := bodyWords A) rfl fun b hb ↦ ?_
    have lane : ∀ e : LeanVM.Parameters.K, e.lane.toNat < 2 ^ 64 := fun e ↦ e.lane.toNat_lt
    have hf := h.frame
    have hr := h.rate
    have p0 := pl 0 (by decide)
    have p1 := pl 1 (by decide)
    have p2 := pl 2 (by decide)
    have p3 := pl 3 (by decide)
    have p4 := pl 4 (by decide)
    have p5 := pl 5 (by decide)
    have p6 := pl 6 (by decide)
    have p7 := pl 7 (by decide)
    have p24 : ptr 24 < 2 ^ 64 := by decide
    have hb : b ∈ headWords x A := hb
    simp only [headWords, header, ProverAsm.Model.Shim.Header.ofInput, publicInputWords, limbWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl) | (rfl | rfl | rfl))) | rfl
    all_goals first | exact lane _ | omega
  all_goals try first
    | (simp only [off, offs, List.take, List.sum_cons, List.sum_nil, List.length_append]; omega)
    | (obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr; rfl)
  · show ptr (off A 7) + (nameBytes A.names).length ≤ 2 ^ 64
    unfold ptr
    omega
  · have hb := bytes_rec (R := R) (d := m.dmem) (a := inAt) (ws := allWords x A) (bs := nameBytes A.names) (fun j hj ↦ hd j hj) fun j hj ↦ hR j hj
    have e : (allWords x A).length = off A 7 := by
      unfold allWords
      rw [List.length_append, head_length, body_length]
    rw [e] at hb
    exact hb

end

/-! ## The caller's memory -/

section
variable (x A) (lo cap : Nat) (ra : BitVec 64) (d : DataMem)

/-- The byte at `p` after the caller's writes: the input, the output's two words, the return address; else as in `d`. -/
def callByte (p : BitVec 64) : UInt8 :=
  if inAt ≤ p.toNat ∧ p.toNat < inAt + recSize x A then recByte (allWords x A) (nameBytes A.names) (p.toNat - inAt)
  else if outAt ≤ p.toNat ∧ p.toNat < outAt + 16 then recByte [bufAt, cap] [] (p.toNat - outAt)
  else if 0x40000008 ≤ p.toNat ∧ p.toNat < 0x40000010 then recByte [ra.toNat] [] (p.toNat - 0x40000008)
  else (d.get? p).getD 0

/-- **The caller's memory**: the bytes from `lo` to `0x40001000`. -/
def callMem : DataMem := writeBytes ∅ (BitVec.ofNat 64 lo) (fun i ↦ callByte x A cap ra d (BitVec.ofNat 64 (lo + i))) (0x40001000 - lo)

/-- **The state at the call.** -/
def callM : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x31000000, rsi := 0x3F000000 }
  dmem := callMem x A lo cap ra d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

section
variable {lo cap : Nat} {ra : BitVec 64} {d : DataMem}

theorem callMem_get (hlo : lo ≤ 4096) (p : BitVec 64) : (callMem x A lo cap ra d).get? p = if lo ≤ p.toNat ∧ p.toNat < 0x40001000 then some (callByte x A cap ra d p) else none := by
  have hp := p.isLt
  have e0 : (BitVec.ofNat 64 lo).toNat = lo := ofNat_toNat (by omega)
  rw [callMem, get?_writeBytes _ _ _ _ _ (by omega)]
  by_cases h : lo ≤ p.toNat ∧ p.toNat < 0x40001000
  · have e1 : (p - BitVec.ofNat 64 lo).toNat = p.toNat - lo := by rw [BitVec.toNat_sub, e0]; omega
    rw [ite_eq_left (by omega), ite_eq_left h, e1, show lo + (p.toNat - lo) = p.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have e1 : ¬ (p - BitVec.ofNat 64 lo).toNat < 0x40001000 - lo := by rw [BitVec.toNat_sub, e0]; omega
    rw [ite_eq_right e1, ite_eq_right h, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem callMem_some (hlo : lo ≤ 4096) {p : BitVec 64} (h1 : 4096 ≤ p.toNat) (h2 : p.toNat < 0x40001000) : ((callMem x A lo cap ra d).get? p).isSome := by
  rw [callMem_get hlo, ite_eq_left ⟨by omega, h2⟩]
  rfl

theorem callMem_mapped (hlo : lo ≤ 4096) {a n : Nat} (h1 : 4096 ≤ a) (h2 : a + n ≤ 0x40001000) : Mapped (callMem x A lo cap ra d) (BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [← BitVec.ofNat_add]
  exact callMem_some hlo (by rw [ofNat_toNat (by omega)]; omega) (by rw [ofNat_toNat (by omega)]; omega)

/-- Below the input's place nothing changes. -/
theorem callMem_same (hlo : lo ≤ 4096) {p : BitVec 64} (h1 : 4096 ≤ p.toNat) (h2 : p.toNat < 0x31000000) (hd : (d.get? p).isSome) : (callMem x A lo cap ra d).get? p = d.get? p := by
  have hI : inAt = 0x31000000 := rfl
  have hO : outAt = 0x3F000000 := rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd
  rw [callMem_get hlo, ite_eq_left ⟨by omega, by omega⟩]
  unfold callByte
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hv]
  rfl

/-- The input's bytes. -/
def inR (x : Input) (A : Areas) (p : BitVec 64) : Prop := inAt ≤ p.toNat ∧ p.toNat < inAt + recSize x A

theorem small_size (h : Small x A) : recSize x A ≤ 0x8000000 := by
  have := h.size
  rw [recSize_eq, ← body_length]
  exact this

/-- **The records in the caller's memory.** -/
theorem callM_raw (hlo : lo ≤ 4096) (h : Small x A) : RawAt (inR x A) (callM x A lo cap ra d) (BitVec.ofNat 64 inAt) (header x A) (ProverAsm.Model.Shim.Contents.ofAreas A) := by
  have hs := small_size h
  have hI : inAt = 0x31000000 := rfl
  refine raw_at h (fun j hj ↦ ?_) fun j hj ↦ ?_
  · have e : (BitVec.ofNat 64 (inAt + j)).toNat = inAt + j := ofNat_toNat (by omega)
    show (callMem x A lo cap ra d).get? _ = _
    rw [callMem_get hlo, ite_eq_left ⟨by omega, by omega⟩]
    unfold callByte
    rw [e, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · unfold inR
    rw [ofNat_toNat (by omega)]
    omega

/-- **The input in the caller's memory.** -/
theorem callM_input (hlo : lo ≤ 4096) (h : Small x A) : InputAt (inR x A) (callMem x A lo cap ra d) (BitVec.ofNat 64 inAt) x :=
  let ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h.counts
  Deployment.C11.Target.admitInput.2 x A _ (callM x A lo cap ra d) _ _ _ _ _ _ _ _ _ h.encodes h.frame c1 c2 c3 c4 c5 c6 c7 c8 (callM_raw hlo h)

/-- **The output's struct.** -/
theorem callM_output (hlo : lo ≤ 4096) (hs : recSize x A ≤ 0x8000000) {u : Nat} (hu : u = 1 ∨ u = 8) (hc : u * cap ≤ 0x4000000) :
    OutputAt (callMem x A lo cap ra d) (BitVec.ofNat 64 outAt) (BitVec.ofNat 64 bufAt) cap u := by
  have hI : inAt = 0x31000000 := rfl
  have hO : outAt = 0x3F000000 := rfl
  have hB : bufAt = 0x3A000000 := rfl
  have hc' : cap ≤ 0x4000000 := by rcases hu with rfl | rfl <;> omega
  refine ⟨by decide, by decide, ?_, callMem_mapped (a := outAt + 16) hlo (by decide) (by decide), fun _ ↦ ⟨by decide, by rcases hu with rfl | rfl <;> decide, callMem_mapped hlo (by decide) (by omega), ?_⟩⟩
  · rw [show (BitVec.ofNat 64 bufAt).toNat = bufAt from rfl]
    refine words_rec (a := outAt) (ws := [bufAt, cap]) (bs := []) (u := []) (w := []) (fun j hj ↦ ?_) (fun _ _ ↦ trivial) (show 0x3F000000 + 8 * 2 < 2 ^ 63 by decide) rfl fun b hb ↦ ?_
    · have hj : j < 16 := hj
      have e : (BitVec.ofNat 64 (outAt + j)).toNat = outAt + j := ofNat_toNat (by omega)
      rw [callMem_get hlo, ite_eq_left ⟨by omega, by omega⟩]
      unfold callByte
      rw [e, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
  · unfold NoWrap
    rw [ofNat_toNat (by decide)]
    omega

/-- **The return address.** -/
theorem callM_ret (hlo : lo ≤ 4096) (hs : recSize x A ≤ 0x8000000) : retOf (callM x A lo cap ra d) = Int64.ofBitVec ra := by
  have hI : inAt = 0x31000000 := rfl
  have hO : outAt = 0x3F000000 := rfl
  refine LibcWitness.retOf_word (wordAt_of_digits (Nat.lt_of_lt_of_le ra.isLt (by decide)) fun i hi ↦ ?_)
  have e : (0x40000008#64 + BitVec.ofNat 64 i).toNat = 0x40000008 + i := by bv_omega
  show (callMem x A lo cap ra d).get? (0x40000008#64 + BitVec.ofNat 64 i) = _
  rw [callMem_get hlo, ite_eq_left ⟨by omega, by omega⟩]
  unfold callByte recByte
  rw [e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ite_eq_left (by simpa using hi), show i / 8 = 0 by omega, show i % 8 = i by omega]
  exact congrArg some (UInt8.toNat_inj.1 (by simp))

end

/-! ## The state before the call -/

/-- **A state of the process between two calls, whose free part has room for a call.** The prover keeps the bytes `K`. Its data memory is that from `lo` to `0x40001000`; from `0x31000000` on, and below the address 4096, there is nothing of the prover's nor of the
heap. -/
structure Base [Host] (p : Thread) (σ : RtState) (K : BitVec 64 → Prop) (m : MachineData) (lo : Nat) : Prop where
  inv : Inv p σ K m
  there : ∀ q : BitVec 64, lo ≤ q.toNat → q.toNat < 0x40001000 → (m.dmem.get? q).isSome
  kept : ∀ q, K q → 4096 ≤ q.toNat ∧ q.toNat < 0x31000000 ∧ ¬ σ.own q
  own : ∀ q, σ.own q → q.toNat < 0x31000000 ∨ InHole q
  live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → 4096 ≤ q.toNat ∧ q.toNat < 0x31000000

/-- **The bytes that no process maps.** -/
def NoByte (q : BitVec 64) : Prop := InHole q ∨ q.toNat < 4096

/-- **Another model of the C library at the same state**: `rt'` at `σ'`, which may own bytes that no process has, and owns no other than `rt` at `σ`. -/
structure Again (rt rt' : Runtime) (σ σ' : RtState) (d : DataMem) : Prop where
  threads : SameThreads σ σ'
  live : σ'.live = σ.live
  own : ∀ q, σ'.own q → σ.own q ∨ NoByte q
  inv : ∀ d', rt.Inv σ d → (∀ q, σ.own q → ¬ NoByte q → d'.get? q = d.get? q) → (∀ q, NoByte q → ¬ σ.own q → σ'.own q → d'.get? q = none) → (∀ q, NoByte q → σ.own q → d'.get? q = d.get? q) → rt'.Inv σ' d'

/-- The model stays. -/
theorem Again.refl (rt : Runtime) (σ : RtState) (d : DataMem) : Again rt rt σ σ d where
  threads := ⟨rfl, rfl⟩
  live := rfl
  own _ := .inl
  inv d' h h1 _ h3 := rt.inv_frame σ d d' h fun q hq ↦ by
    by_cases hn : NoByte q
    · exact h3 q hn hq
    · exact h1 q hq hn

section
variable [Host] {p : Thread} {rt' : Runtime} {σ σ' : RtState} {K : BitVec 64 → Prop} {m : MachineData} {lo0 lo cap n Sw : Nat} {ra : BitVec 64}

theorem bytes_kept (B : Base p σ K m lo0) {q : BitVec 64} (h : ¬ GotApart q 1) : K q := by
  obtain ⟨-, M, t, -, hK⟩ := B.inv
  exact hK q (.inr (.inr h))

/-- **The caller's step is one that the end statements allow.** `hown`: what the model owned of the bytes that no process has is none. -/
theorem between_base (B : Base p σ K m lo0) (h0 : lo0 ≤ lo) (hlo : lo ≤ 4096) (T : Again p.rt rt' σ σ' m.dmem) (hdown : ∀ q : BitVec 64, σ.own q → ¬ NoByte q ∨ (m.dmem.get? q = none ∧ (q.toNat < lo ∨ InHole q)))
    (hup : ∀ q, σ'.own q → NoByte q → q.toNat < lo ∨ InHole q) :
    Between { p with rt := rt', Sw := Sw } K σ m σ' (callM x A lo cap ra m.dmem) := by
  obtain ⟨⟨hi, hl, hg⟩, -⟩ := id B.inv
  have same : ∀ q : BitVec 64, 4096 ≤ q.toNat → q.toNat < 0x31000000 → (callMem x A lo cap ra m.dmem).get? q = m.dmem.get? q := fun q h1 h2 ↦ callMem_same hlo h1 h2 (B.there q (by omega) (by omega))
  have none_ : ∀ q : BitVec 64, q.toNat < lo ∨ InHole q → (callMem x A lo cap ra m.dmem).get? q = none := fun q hq ↦ by
    rw [callMem_get hlo, ite_eq_right]
    unfold InHole at hq
    omega
  have hinv : rt'.Inv σ' (callMem x A lo cap ra m.dmem) := by
    refine T.inv _ hi (fun q hq hn ↦ ?_) (fun q hn _ hq ↦ none_ q (hup q hq hn)) fun q hn hq ↦ ?_
    · have h1 : ¬ q.toNat < 4096 := fun h ↦ hn (.inr h)
      exact same q (by omega) ((B.own q hq).resolve_right fun h ↦ hn (.inl h))
    · obtain ⟨h1, h2⟩ := (hdown q hq).resolve_left fun h ↦ h hn
      rw [h1, none_ q h2]
  have hown : ∀ q : BitVec 64, 4096 ≤ q.toNat → q.toNat < 0x31000000 → σ'.own q → σ.own q := fun q h1 h2 hq ↦ (T.own q hq).resolve_right fun h ↦ by
    unfold NoByte InHole at h
    omega
  have hla : LiveApart σ' (callMem x A lo cap ra m.dmem) := by
    refine ⟨fun b hb i hi ho ↦ ?_, by unfold LiveDisjoint; rw [T.live]; exact hl.2.1, fun b hb ↦ ?_⟩
    · rw [T.live] at hb
      have hq := B.live b hb _ (ProverAsm.Runtime.inRange_add hi)
      exact hl.1 b hb i hi (hown _ hq.1 hq.2 ho)
    · rw [T.live] at hb
      refine ⟨fun i hi ↦ ?_, (hl.2.2 b hb).2⟩
      have hq := B.live b hb _ (ProverAsm.Runtime.inRange_add hi)
      exact callMem_some hlo hq.1 (by omega)
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, K (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ bytes_kept B fun h ↦ h l hl i hi (by unfold InRange; simp)
  refine ⟨⟨T.threads, hla, fun q hq ↦ same q (B.kept q hq).1 (B.kept q hq).2.1, fun q hq ho ↦ (B.kept q hq).2.2 (hown q (B.kept q hq).1 (B.kept q hq).2.1 ho), fun b hb _ ↦ T.live.symm ▸ hb, fun b hb ↦ .inl (T.live ▸ hb)⟩,
    fun q hq ↦ by rw [show (callM x A lo cap ra m.dmem).dmem.get? q = _ from none_ q (.inr hq)]; rfl, hinv, hla, fun l hs ↦ ?_, fun b hb ↦ hg.2.1 b (T.live ▸ hb), hg.2.2⟩
  refine ⟨(hg.1 l hs).1.of_agree fun i hi ↦ same _ (B.kept _ (got l hs i hi)).1 (B.kept _ (got l hs i hi)).2.1, (hg.1 l hs).2.1, fun i hi ho ↦ ?_⟩
  have h := B.kept _ (got l hs i hi)
  exact h.2.2 (hown _ h.1 h.2.1 ho)

omit [Host] in
/-- The objects of the call are the input, the output's struct, the buffer and the stack. -/
theorem call_where (hs : recSize x A ≤ 0x8000000) {u : Nat} (hc : u * cap ≤ 0x4000000) (hn : n ≤ 0x800000) {q : BitVec 64} (h : CallByte n u (inR x A) (BitVec.ofNat 64 bufAt) cap (callM x A lo cap ra m.dmem) q) :
    0x31000000 ≤ q.toNat ∧ q.toNat < 0x40001000 := by
  have hI : inAt = 0x31000000 := rfl
  have hB : (BitVec.ofNat 64 bufAt).toNat = 0x3A000000 := rfl
  rcases h with h | h | h | h
  · unfold inR at h
    omega
  · have h : InRange 0x3F000000#64 32 q := h
    unfold InRange at h
    bv_omega
  · unfold InRange at h
    rw [BitVec.toNat_sub, hB] at h
    have := q.isLt
    omega
  · have h : InRange (0x40000008#64 - BitVec.ofNat 64 n) (n + 8) q := h
    unfold InRange at h
    bv_omega

omit [Host] in
theorem stack_at (hn : n ≤ 0x800000) {q : BitVec 64} (h : scratchRet (callM x A lo cap ra m.dmem) n q) : 0x3F800008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have h : InRange (0x40000008#64 - BitVec.ofNat 64 n) (n + 8) q := h
  unfold InRange at h
  bv_omega

omit [Host] in
theorem out_at {q : BitVec 64} (h : InRange (reg (callM x A lo cap ra m.dmem) .rsi) 32 q) : 0x3F000000 ≤ q.toNat ∧ q.toNat < 0x3F000020 := by
  have h : InRange 0x3F000000#64 32 q := h
  unfold InRange at h
  bv_omega

omit [Host] in
theorem buf_at {k : Nat} (hc : k ≤ 0x4000000) {q : BitVec 64} (h : InRange (BitVec.ofNat 64 bufAt) k q) : 0x3A000000 ≤ q.toNat ∧ q.toNat < 0x3E000000 := by
  have hB : (BitVec.ofNat 64 bufAt).toNat = 0x3A000000 := rfl
  unfold InRange at h
  rw [BitVec.toNat_sub, hB] at h
  have := q.isLt
  omega

omit [Host] in
/-- The objects of the call are apart. -/
theorem apart_base (hs : recSize x A ≤ 0x8000000) {k : Nat} (hc : k ≤ 0x4000000) (hn : n ≤ 0x800000) : let c := callM x A lo cap ra m.dmem
    (∀ q, inR x A q → ¬ InRange (reg c .rsi) 32 q ∧ ¬ InRange (BitVec.ofNat 64 bufAt) k q ∧ ¬ scratchRet c n q) ∧
      (∀ q, InRange (reg c .rsi) 32 q → ¬ InRange (BitVec.ofNat 64 bufAt) k q ∧ ¬ scratchRet c n q) ∧ ∀ q, InRange (BitVec.ofNat 64 bufAt) k q → ¬ scratchRet c n q := by
  have hI : inAt = 0x31000000 := rfl
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq h ↦ ?_⟩
  · unfold inR at hq
    exact ⟨fun h ↦ by have := out_at h; omega, fun h ↦ by have := buf_at hc h; omega, fun h ↦ by have := stack_at hn h; omega⟩
  · have := out_at hq
    exact ⟨fun h ↦ by have := buf_at hc h; omega, fun h ↦ by have := stack_at hn h; omega⟩
  · have := buf_at hc hq
    have := stack_at hn h
    omega

omit [Host] in
theorem stack_ok (hlo : lo ≤ 4096) (hn : n ≤ 0x800000) : StackOk (callM x A lo cap ra m.dmem) n := by
  refine ⟨show n ≤ (0x40000008#64).toNat from Nat.le_trans hn (by decide), show (0x40000008#64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
  show Mapped (callMem x A lo cap ra m.dmem) (0x40000008#64 - BitVec.ofNat 64 n) (n + 8)
  have e : 0x40000008#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := by bv_omega
  rw [e]
  exact callMem_mapped hlo (by omega) (by omega)

theorem heap_off (B : Base p σ K m lo0) (T : Again p.rt rt' σ σ' m.dmem) (hn : n ≤ 0x800000) : StackOffLive σ' (rspOf (callM x A lo cap ra m.dmem) - BitVec.ofNat 64 n) (n + 8) := fun b hb ↦ by
  rw [T.live] at hb
  have hl := B.inv.1.2.1.2.2 b hb
  refine ProverAsm.Runtime.Fragment.apart_of_disjoint hl.2.2.2.2.1 (Nat.succ_pos _) hl.2.1 ?_ fun q hq hx ↦ ?_
  · show (0x40000008#64 - BitVec.ofNat 64 n).toNat + (n + 8) ≤ 2 ^ 64
    bv_omega
  · have := B.live b hb q hq
    have := stack_at (x := x) (A := A) (lo := lo) (cap := cap) (ra := ra) (m := m) hn hx
    omega

theorem own_off (B : Base p σ K m lo0) (T : Again p.rt rt' σ σ' m.dmem) (hs : recSize x A ≤ 0x8000000) {u : Nat} (hc : u * cap ≤ 0x4000000) (hn : n ≤ 0x800000) :
    ∀ q, CallByte n u (inR x A) (BitVec.ofNat 64 bufAt) cap (callM x A lo cap ra m.dmem) q → ¬ σ'.own q ∧ ¬ K q := fun q hq ↦ by
  have h := call_where hs hc hn hq
  refine ⟨fun ho ↦ ?_, fun hk ↦ ?_⟩
  · rcases T.own q ho with ho | ho
    · have := B.own q ho
      unfold InHole at this
      omega
    · unfold NoByte InHole at ho
      omega
  · have := B.kept q hk
    omega

/-- **The call after it is a proper call of Prove.** `hout`, `hstop`: the return address is at no code of the prover and at no function that ends the process. -/
theorem properProve_base (B : Base p σ K m lo0) (hlo : lo ≤ 4096) (T : Again p.rt rt' σ σ' m.dmem) (h : Small x A) (hv : ValidInput x) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hc : cap ≤ 0x4000000) (hn : n ≤ 0x800000)
    (htp : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp) (hback : ¬ Host.library.entry (Int64.ofBitVec ra))
    (hroom : 2 * rt'.budget + 131072 ≤ n ∧ rt'.budget + 68736 ≤ Sw)
    (hout : ∀ f ∈ X64.proverFunctions ++ X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, Int64.ofBitVec ra ≠ Host.addrOf (k + i)) (hstop : ∀ l ∈ stopEntries, Int64.ofBitVec ra ≠ Kraken.label! l) :
    ProperProve { p with rt := rt', Sw := Sw } K σ' ⟨x, inR x A, BitVec.ofNat 64 bufAt, cap, n⟩ (callM x A lo cap ra m.dmem) := by
  have hs := small_size h
  have hc1 : 1 * cap ≤ 0x4000000 := by omega
  have hret : retOf (callM x A lo cap ra m.dmem) = Int64.ofBitVec ra := callM_ret hlo hs
  exact {
    valid := hv
    hints := hf
    rate := h.rate
    input := callM_input hlo h
    output := callM_output hlo hs (.inl rfl) hc1
    wrap := show (0x3F000000#64).toNat + 32 ≤ 2 ^ 64 by decide
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    flag := rfl
    outside := fun f hm k hk i hi ↦ by rw [hret]; exact hout f hm k hk i hi
    handlers := fun l hl ↦ by rw [hret]; exact hstop l hl
    thread := htp.symm
    back := by rw [hret]; exact hback
    stack := stack_ok hlo hn
    room := hroom
    apart := apart_base hs hc hn
    own := own_off B T hs hc1 hn
    heap := heap_off B T hn }

/-- **The call after it is a proper call of Execute**, which needs less stack. -/
theorem proper_base (B : Base p σ K m lo0) (hlo : lo ≤ 4096) (T : Again p.rt rt' σ σ' m.dmem) (h : Small x A) (hv : ValidInput x) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hc : 8 * cap ≤ 0x4000000) (hn : n ≤ 0x800000)
    (htp : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp) (hback : ¬ Host.library.entry (Int64.ofBitVec ra))
    (hroom : rt'.budget + 32768 ≤ n ∧ rt'.budget + 8224 ≤ Sw)
    (hout : ∀ f ∈ X64.proverFunctions ++ X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, Int64.ofBitVec ra ≠ Host.addrOf (k + i)) :
    Proper { p with rt := rt', Sw := Sw } K σ' ⟨x, inR x A, BitVec.ofNat 64 bufAt, cap, n⟩ (callM x A lo cap ra m.dmem) := by
  have hs := small_size h
  have hret : retOf (callM x A lo cap ra m.dmem) = Int64.ofBitVec ra := callM_ret hlo hs
  exact {
    valid := hv
    hints := hf
    input := callM_input hlo h
    output := callM_output hlo hs (.inr rfl) hc
    width := by dsimp only; omega
    wrap := show (0x3F000000#64).toNat + 32 ≤ 2 ^ 64 by decide
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    flag := rfl
    outside := fun f hm k hk i hi ↦ by rw [hret]; exact hout f hm k hk i hi
    thread := htp.symm
    back := by rw [hret]; exact hback
    stack := stack_ok hlo hn
    room := hroom
    apart := apart_base hs hc hn
    own := own_off B T hs hc hn
    heap := heap_off B T hn }

end

end ProverX64V3Clmul.Shim.ProveJoin.Example

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.raw_at
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.between_base
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.properProve_base
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.proper_base
