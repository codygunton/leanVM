module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface
public import ProverAsm.Model.Shim.Stack

/-!
# The encode loop's model, an instruction at a time

`Program::new`'s encode loop (`.LBB188_19` to `.LBB188_73`) stores instruction `pc`'s twelve tuple
words (`tupOf`, `encode`'s, which never fails: `encode_eq`) at `(3 + i) n + pc` (`pcWrites`). The
stacked words after instruction `pc` are those before it with its writes (`stackedUpTo_succ`); their
word `j` is the write at `j` or the word before (`stackedUpTo_succ_getElem?`). `opnds` are the
offsets each arm hands `g_pow`, in the order of its calls.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Model.Shim (encode stackWrites gPowWord busBits opcodeSlot encode_valid
  foldl_setIfInBounds_getElem? foldl_setIfInBounds_size index_div_mod)
open ProverAsm.Model.Execute (Op)
open ProverX64V3Clmul.Shim.ProgramNew

@[expose] public section

/-- An instruction's twelve tuple words, as `encode` gives them. -/
def tupOf (op : Op) : List Nat := (encode op).getD []

/-- **`encode` never fails**: a `KECCAK`'s flags are valid by construction. -/
theorem encode_eq (op : Op) : encode op = some (tupOf op) := by
  obtain ⟨t, ht, -⟩ := encode_valid op
  simp [tupOf, ht]

theorem encode_isSome (op : Op) : (encode op).isSome := by
  rw [encode_eq]; rfl

/-- The offsets an instruction's arm hands `g_pow`, in the order of its calls. -/
def opnds : Op → List Nat
  | .xor a b c => [a, b, c]
  | .mul a b c => [a, b, c]
  | .set o _ => [o]
  | .deref o1 o2 o3 _ => [o1, o2, o3]
  | .jump a b c => [a, b, c]
  | .keccak m tail b8 cap out x _ => [m[0], m[1], m[2], m[3], tail, b8, cap, out, x[0], x[1]]

/-- Instruction `pc`'s writes into the stacked words: tuple word `i` at `(3 + i) n + pc`. -/
def pcWrites (n pc : Nat) (t : List Nat) : List (Nat × Nat) :=
  (List.range 12).map fun i ↦ ((opcodeSlot + i) * n + pc, t.getD i 0)

theorem length_flatMap_pcWrites (n m : Nat) (f : Nat → List Nat) :
    ((List.range m).flatMap fun pc ↦ pcWrites n pc (f pc)).length = 12 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [pcWrites]
    omega

/-- The first `12 m` of `stackWrites` are the writes of the first `m` instructions. -/
theorem stackWrites_take {n m : Nat} (ts : List (List Nat)) (h : m ≤ n) :
    (stackWrites n ts).take (12 * m) =
      (List.range m).flatMap fun pc ↦ pcWrites n pc (ts.getD pc []) := by
  have hn : n = m + (n - m) := by omega
  have hs : stackWrites n ts = ((List.range m).flatMap fun pc ↦ pcWrites n pc (ts.getD pc [])) ++
      ((List.range (n - m)).map (m + ·)).flatMap fun pc ↦ pcWrites n pc (ts.getD pc []) := by
    rw [← List.flatMap_append, ← List.range_add, ← hn]
    rfl
  rw [hs, List.take_left' (length_flatMap_pcWrites n m _)]

theorem getD_tuplesOf {prog : List Op} {m i : Nat} (hi : i < m) (hm : m ≤ prog.length) :
    (tuplesOf (prog.take m)).getD i [] = tupOf (prog[i]'(by omega)) := by
  simp [tuplesOf, tupOf, List.getD_eq_getElem?_getD, hi,
    List.getElem?_eq_getElem (show i < prog.length by omega)]

/-- The stacked words after the first `pc` instructions, their own writes only. -/
theorem stackedUpTo_eq (prog : List Op) {pc : Nat} (h : pc ≤ prog.length) :
    stackedUpTo prog.length pc (tuplesOf (prog.take pc)) =
      ((List.range pc).flatMap fun q ↦ pcWrites prog.length q
          ((tuplesOf (prog.take pc)).getD q [])).foldl
        (fun a w ↦ a.setIfInBounds w.1 w.2) (Array.replicate (prog.length <<< busBits) 0) := by
  rw [stackedUpTo, stackWrites_take _ h]

/-- **One more instruction stored**: the stacked words after instruction `pc` are those before it
with its writes. -/
theorem stackedUpTo_succ (prog : List Op) {pc : Nat} (h : pc < prog.length) :
    stackedUpTo prog.length (pc + 1) (tuplesOf (prog.take (pc + 1))) =
      (pcWrites prog.length pc (tupOf prog[pc])).foldl (fun a w ↦ a.setIfInBounds w.1 w.2)
        (stackedUpTo prog.length pc (tuplesOf (prog.take pc))) := by
  rw [stackedUpTo_eq prog (show pc + 1 ≤ prog.length by omega), stackedUpTo_eq prog h.le,
    List.range_succ, List.flatMap_append, List.foldl_append]
  congr 1
  · congr 1
    refine List.flatMap_congr fun q hq ↦ ?_
    have hq := List.mem_range.mp hq
    rw [getD_tuplesOf (by omega) (by omega), getD_tuplesOf hq h.le]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [getD_tuplesOf (by omega) (by omega)]

theorem pcWrites_pairwise {n pc : Nat} (h : pc < n) (t : List Nat) :
    (pcWrites n pc t).Pairwise fun x y ↦ x.1 ≠ y.1 := by
  have hn : 0 < n := by omega
  unfold pcWrites
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i i'} hii' heq ↦ ?_
  have h1 := (index_div_mod (s := opcodeSlot + i) hn h).1
  have h2 := (index_div_mod (s := opcodeSlot + i') hn h).1
  simp only at heq
  rw [heq] at h1
  omega

theorem size_stackedUpTo (n pc : Nat) (ts : List (List Nat)) :
    (stackedUpTo n pc ts).size = 16 * n := by
  rw [stackedUpTo, foldl_setIfInBounds_size, Array.size_replicate, Nat.shiftLeft_eq]
  show n * 2 ^ 4 = 16 * n
  omega

/-- The write of instruction `pc` at `j`, if any: tuple word `i` at `j = (3 + i) n + pc`. -/
theorem lookup_pcWrites {n pc : Nat} (h : pc < n) (t : List Nat) {i : Nat} (hi : i < 12) :
    (pcWrites n pc t).lookup ((3 + i) * n + pc) = some (t.getD i 0) := by
  rw [ProverAsm.Model.Shim.lookup_eq_some_iff (pcWrites_pairwise h t)]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- **The stacked words after instruction `pc`**: tuple word `i` of instruction `pc` at
`(3 + i) n + pc`, the words before elsewhere. -/
theorem stackedUpTo_succ_getElem? (prog : List Op) {pc : Nat} (h : pc < prog.length) (j : Nat) :
    (stackedUpTo prog.length (pc + 1) (tuplesOf (prog.take (pc + 1))))[j]? =
      if j < 16 * prog.length then
        some (((pcWrites prog.length pc (tupOf prog[pc])).lookup j).getD
          ((stackedUpTo prog.length pc (tuplesOf (prog.take pc)))[j]?.getD 0))
      else none := by
  rw [stackedUpTo_succ prog h, foldl_setIfInBounds_getElem? _ _ _ (pcWrites_pairwise h _),
    size_stackedUpTo]

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
