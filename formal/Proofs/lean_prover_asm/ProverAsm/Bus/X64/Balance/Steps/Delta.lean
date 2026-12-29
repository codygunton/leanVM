module

public import ProverAsm.Bus.X64.Balance.Steps.Windows

/-!
# `prove_balance`'s groups: the delta's terms, the model and the facts

Window `j`'s delta (`LeafBlock::delta`) adds `group[j + 1]`'s terms (region 7 at 2034, ghost 117) one by one
(`add_term`) to the copy of `group[j]`'s, in the `Vec` at `272(%rsp)` (capacity, buffer, length: ghosts 1034 to
1036). At 2034 the `Vec` holds `dts bs j t`, the fold of `add_term` over the first `t` terms. The search for the
term's source runs over the `Vec`'s entries by the source's kind (2102 and 2097 a column, 2118 and 2113 a product,
2057 the index); the term is then pushed (2064 to 2085, with `grow_one` at 2069) or summed into the entry found
(2128), the entry dropped by `swap_remove` when the sum is zero (2151, 2153).

An `E`'s sum is the XOR of its three 64-bit limbs (`limbW_add`); it is zero when its limbs are (`eq_zero_iff`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Contract.Sort (ElemsAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## The model -/

/-- **Limb `k` of a sum** is the XOR of the summands' limbs `k`. -/
theorem limbW_add (x y : LeanVM.Parameters.E) (k : Nat) : limbW (x + y) k = limbW x k ^^^ limbW y k := by
  unfold limbW
  split <;> exact UInt64.toNat_xor _ _

/-- **An `E` is zero** when its three limbs are. -/
theorem eq_zero_iff (x : LeanVM.Parameters.E) : x = 0 ↔ ∀ k < 3, limbW x k = 0 := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have e : ∀ u : UInt64, u.toNat = 0 ↔ u = 0 := fun u => by
    rw [← UInt64.toNat_inj]
    rfl
  show LeanVM.Parameters.E.ofLimbs ⟨a⟩ ⟨b⟩ ⟨c⟩ = LeanVM.Parameters.E.ofLimbs ⟨0⟩ ⟨0⟩ ⟨0⟩ ↔ _
  simp only [LeanVM.Parameters.E.ofLimbs.injEq, LeanVM.Parameters.K.ofLane.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩ k hk
    interval_cases k <;> rfl
  · intro h
    exact ⟨(e a).mp (h 0 (by decide)), (e b).mp (h 1 (by decide)), (e c).mp (h 2 (by decide))⟩

/-- **The delta's terms after `t` of `group[j + 1]`'s**: `add_term` folded over them from `group[j]`'s. -/
def dts (bs : List LeafBlock) (j t : Nat) : Array Term :=
  ((bs.getD (j + 1) default).terms.toList.take t).foldl addTerm (bs.getD j default).terms

/-- Term `t` of `group[j + 1]`. -/
def uT (bs : List LeafBlock) (j t : Nat) : Term := (bs.getD (j + 1) default).terms.getD t default

theorem dts_zero (bs : List LeafBlock) (j : Nat) : dts bs j 0 = (bs.getD j default).terms := by
  simp [dts]

theorem dts_succ {bs : List LeafBlock} {j t : Nat} (ht : t < (bs.getD (j + 1) default).terms.size) :
    dts bs j (t + 1) = addTerm (dts bs j t) (uT bs j t) := by
  unfold dts uT
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simpa using ht)]
  rw [List.getD_eq_getElem?_getD] at ht
  simp [Array.getD, ht]

/-- After all of `group[j + 1]`'s terms, the delta's. -/
theorem dts_all (bs : List LeafBlock) (j : Nat) :
    dts bs j (bs.getD (j + 1) default).terms.size =
      ((bs.getD j default).delta (bs.getD (j + 1) default)).terms := by
  unfold dts LeafBlock.delta
  rw [List.take_of_length_le (by simp), Array.foldl_toList]

/-- **`add_term` of a new source** pushes the term. -/
theorem addTerm_push {ts : Array Term} {u : Term} (h : ∀ k (hk : k < ts.size), ts[k].1 ≠ u.1) :
    addTerm ts u = ts.push u := by
  unfold addTerm
  rw [Array.findIdx?_eq_none_iff.mpr fun v hv => by
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hv
    simpa using h k hk]

/-- **`add_term` of a source at `i`** (its first): the coefficients summed there, the entry dropped when zero. -/
theorem addTerm_found {ts : Array Term} {u : Term} {i : Nat} (hi : i < ts.size) (hs : ts[i].1 = u.1)
    (hf : ∀ k (hk : k < ts.size), k < i → ts[k].1 ≠ u.1) :
    addTerm ts u = if ts[i].2 + u.2 = 0 then swapRemove (ts.setIfInBounds i (u.1, ts[i].2 + u.2)) i
      else ts.setIfInBounds i (u.1, ts[i].2 + u.2) := by
  unfold addTerm
  rw [Array.findIdx?_eq_some_iff_getElem.mpr ⟨hi, by simpa using hs, fun k hk => by
    simpa using hf k (by omega) hk⟩]
  simp only [getElem!_pos ts i hi, Array.set!_eq_setIfInBounds]

/-- The entries of `swap_remove(i)` of `a`: entry `i` the last, the others kept. -/
theorem swapRemove_get {α : Type} [Inhabited α] {a : Array α} {i k : Nat} (hi : i < a.size)
    (hk : k + 1 < a.size) :
    (swapRemove a i).getD k default = if k = i then a.getD (a.size - 1) default else a.getD k default := by
  unfold swapRemove
  split
  · rename_i hlt
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_pop, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    simp only [Array.size_setIfInBounds, show k < a.size - 1 by omega, ↓reduceIte]
    split
    · rename_i h
      subst h
      simp [Array.back!, getElem!_pos a (a.size - 1) (by omega),
        Array.getElem?_eq_getElem (by omega : a.size - 1 < a.size)]
    · rename_i h
      simp [Ne.symm h]
  · rename_i hge
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_pop]
    simp only [show k < a.size - 1 by omega, ↓reduceIte, show k ≠ i by omega]

theorem swapRemove_size {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    (swapRemove a i).size = a.size - 1 := by
  unfold swapRemove
  split <;> simp

/-- `add_term` adds at most one entry. -/
theorem addTerm_size_le (ts : Array Term) (u : Term) : (addTerm ts u).size ≤ ts.size + 1 := by
  unfold addTerm
  split
  · dsimp only
    split
    · rw [swapRemove_size, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
    · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
  · simp

/-- Terms added one by one: at most one entry each. -/
theorem foldl_addTerm_size_le : ∀ (l : List Term) (a : Array Term), (l.foldl addTerm a).size ≤ a.size + l.length
  | [], a => by simp
  | u :: l, a => by
    have h1 := foldl_addTerm_size_le l (addTerm a u)
    have h2 := addTerm_size_le a u
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The delta after `t` of `group[j + 1]`'s terms: at most `group[j]`'s terms and `t` more. -/
theorem dts_size_le (bs : List LeafBlock) (j t : Nat) :
    (dts bs j t).size ≤ (bs.getD j default).terms.size + t := by
  have h1 := foldl_addTerm_size_le ((bs.getD (j + 1) default).terms.toList.take t) (bs.getD j default).terms
  have h2 := List.length_take_le t (bs.getD (j + 1) default).terms.toList
  unfold dts
  omega

/-- `48 x`, as the delta's loop computes it. -/
theorem nbytes3_eval [Kraken.Labels] {env : Env} {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n)
    (hn : 48 * n < 2 ^ 64) : (nbytes3 x).eval env = BitVec.ofNat 64 (48 * n) := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (x.eval env)
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  rw [hx, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show n + n * 2 = 3 * n by omega, shl4_ofNat (by omega)]
  congr 1
  omega

/-- The next pair's slot: `8 + (b + 8 j)`. -/
theorem slot8 (b : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (off b (8 * j)) = off b (8 * (j + 1)) := by
  rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, BitVec.add_comm]
  show off (off b (8 * j)) 8 = _
  rw [off_off, show 8 * j + 8 = 8 * (j + 1) by omega]

/-! ## A term in memory -/

/-- **A source's words**: the tag at `0`, then its fields at `8` and `16` as the kind has them. -/
def SrcW (tag f8 f16 : BitVec 64) : Source → Prop
  | .col c => tag = BitVec.ofNat 64 0 ∧ f8 = BitVec.ofNat 64 c ∧ c < 2 ^ 64
  | .prod a b => tag = BitVec.ofNat 64 1 ∧ f8 = BitVec.ofNat 64 a ∧ f16 = BitVec.ofNat 64 b ∧ a < 2 ^ 64 ∧ b < 2 ^ 64
  | .index => tag = BitVec.ofNat 64 2

/-- A source's tag. -/
def tagOf : Source → Nat
  | .col _ => 0
  | .prod _ _ => 1
  | .index => 2

/-- **A term's coefficient's limbs** in the frame's slots `16`, `32`, `64` (ghosts 1002, 1004, 1008). -/
def CoefG (g : Nat → BitVec 64) (c : LeanVM.Parameters.E) : Prop :=
  g 1004 = BitVec.ofNat 64 (limbW c 0) ∧ g 1008 = BitVec.ofNat 64 (limbW c 1) ∧
    g 1002 = BitVec.ofNat 64 (limbW c 2)

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- The low 4 bytes of a small `usize`. -/
theorem load4_small {r o n : Nat} (hn : n < 3) (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) :
    env.load r o 4 = BitVec.ofNat 64 n := by
  have hb := bytes_of_usizeAt h
  rw [Env.load_of_bytesAt (bs := (List.range 4).map (Sym.byteOf (BitVec.ofNat 64 n))) (by simp) fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    simpa using hb i (by omega)]
  interval_cases n <;> decide

/-- **A term's words, loaded** through region `r` at it: its source's (`SrcW`), its tag's low 4 bytes, its
coefficient's limbs. -/
theorem term_loads {r : Nat} {v : Term} (h : TermAt env.mem0 (env.base r) v) :
    SrcW (env.load r 0 8) (env.load r 8 8) (env.load r 16 8) v.1 ∧ env.load r 0 4 = BitVec.ofNat 64 (tagOf v.1) ∧
      ∀ k < 3, env.load r (24 + 8 * k) 8 = BitVec.ofNat 64 (limbW v.2 k) := by
  obtain ⟨hs, hc⟩ := h
  have b0 : env.base r + BitVec.ofNat 64 0 = env.base r := BitVec.add_zero _
  refine ⟨?_, ?_, fun k hk => load_usize (by rw [← off, ← off_off]; exact e_usize hc hk)⟩
  · rcases v with ⟨_ | _ | _, c⟩ <;> dsimp only [SrcW] at hs ⊢
    · exact ⟨load_usize (by rw [b0]; exact hs.1), load_usize hs.2, hs.2.1⟩
    · exact ⟨load_usize (by rw [b0]; exact hs.1), load_usize hs.2.1, load_usize hs.2.2, hs.2.1.1, hs.2.2.1⟩
    · exact load_usize (by rw [b0]; exact hs)
  · rcases v with ⟨_ | _ | _, c⟩ <;> dsimp only [tagOf] at hs ⊢
    · exact load4_small (by decide) (by rw [b0]; exact hs.1)
    · exact load4_small (by decide) (by rw [b0]; exact hs.1)
    · exact load4_small (by decide) (by rw [b0]; exact hs)

end

/-- A source's tag, from its words' tag. -/
theorem tag_of_srcW {tag f8 f16 : BitVec 64} {s : Source} (hs : SrcW tag f8 f16 s) {τ : Nat}
    (ht : tag = BitVec.ofNat 64 τ) (hτ : τ < 3) : tagOf s = τ := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs <;> dsimp only [tagOf]
  · exact ofNat_inj (by decide) (by omega) (hs.1.symm.trans ht)
  · exact ofNat_inj (by decide) (by omega) (hs.1.symm.trans ht)
  · exact ofNat_inj (by decide) (by omega) (hs.symm.trans ht)

/-- A source's words' tag is below 3. -/
theorem srcW_tag {tag f8 f16 : BitVec 64} {s : Source} (hs : SrcW tag f8 f16 s) :
    tag = BitVec.ofNat 64 0 ∨ tag = BitVec.ofNat 64 1 ∨ tag = BitVec.ofNat 64 2 := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs
  · exact .inl hs.1
  · exact .inr (.inl hs.1)
  · exact .inr (.inr hs)

/-- **A term from its words**: the source's words and the coefficient's limbs at `a`. -/
theorem term_of_words {d : DataMem} {a tag f8 f16 : BitVec 64} {s : Source} {c : LeanVM.Parameters.E}
    (hs : SrcW tag f8 f16 s) (h0 : UsizeAt d a tag.toNat) (h8 : UsizeAt d (off a 8) f8.toNat)
    (h16 : UsizeAt d (off a 16) f16.toNat) (hc : ∀ k < 3, UsizeAt d (off a (24 + 8 * k)) (limbW c k)) :
    TermAt d a (s, c) := by
  refine ⟨?_, usize_e fun k hk => by rw [off_off]; exact hc k hk⟩
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs ⊢
  · obtain ⟨rfl, rfl, hc⟩ := hs
    rw [toNat_ofNat_lt hc] at h8
    exact ⟨h0, h8⟩
  · obtain ⟨rfl, rfl, rfl, ha, hb⟩ := hs
    rw [toNat_ofNat_lt ha] at h8
    rw [toNat_ofNat_lt hb] at h16
    exact ⟨h0, h8, h16⟩
  · subst hs
    exact h0

/-! ## The window's context -/

/-- **Window `j`'s context**: the group (`GS'`) in the blocks `L1` of capacity `cap` at `96(%rsp)` (1012); `filled`
the model's group's first `j + 1` blocks in the blocks `Lf`, `j + 1` at `2104(%rsp)` (1262); `n - j` at `608(%rsp)`
(1076); `group[j]`'s address at `240(%rsp)` (1029). -/
def WinC (bks : List LeafBlock) (L1 Lf : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) (j : Nat) : Prop :=
  GS' bks L1 g d w i Ln ns p ks cap xs bs tq ∧ g 1012 = BitVec.ofNat 64 cap ∧
    FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧ g 1262 = BitVec.ofNat 64 (j + 1) ∧
    j + 1 < bs.length ∧ g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0)

/-- The ghosts `WinC` reads. -/
def winCG : List Nat := gsG' ++ [1012, 1029, 1076, 1260, 1261, 1262]

/-- `WinC` where its blocks' bytes are kept, the ghosts it reads as they were. -/
theorem WinC.keep {L1 Lf : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (h : WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) (hg : ∀ q ∈ winCG, g' q = g q)
    (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2) (h1 : ∀ q, InBlk L1 q → d'.dmem.get? q = d.dmem.get? q)
    (hf : ∀ q, InBlk Lf q → d'.dmem.get? q = d.dmem.get? q) : WinC bks L1 Lf g' d' w i Ln ns p ks cap xs bs tq j := by
  obtain ⟨hG, h12, hF, h62, hj, h76, h29⟩ := h
  refine ⟨hG.keep (fun q hq => hg q (List.mem_append_left _ hq)) h1, (hg 1012 (by simp [winCG])).trans h12, ?_,
    (hg 1262 (by simp [winCG])).trans h62, hj, (hg 1076 (by simp [winCG])).trans h76,
    (hg 1029 (by simp [winCG])).trans h29⟩
  rw [hg 1261 (by simp [winCG]), hg 1260 (by simp [winCG])]
  exact hF.keep hnw hf

/-- **The next pair's slot**, `group[j + 1]` of window `j + 1`: in the group's buffer, a block of `L1`. -/
theorem WinC.slot {L1 Lf : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (h : WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) : InL L1 (off (g 1020) (8 * (j + 1))) 8 := by
  obtain ⟨hG, -, -, -, hj, -, -⟩ := h
  have hxl : bs.length = xs.length := hG.2.1.1
  obtain ⟨L2, hL1, -, -, hle, -, hnwb, -⟩ := hG.1
  unfold NoWrap at hnwb
  exact ⟨(g 1020, 8 * cap), by rw [hL1]; simp, by dsimp only; rw [off_toNat (by omega)]; omega,
    by dsimp only; rw [off_toNat (by omega)]; omega⟩

/-- **The delta's loop's context**, term `t` of `group[j + 1]`'s `n` next (`t < n`): window `j`'s (`WinC`), its pair's
slot at `104(%rsp)` (1013); `group[j + 1]`'s address at `192(%rsp)` (1024), its terms' end at `8(%rsp)` (1001). -/
def DeltaC (bks : List LeafBlock) (L1 Lf : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) (j t : Nat) : Prop :=
  WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1024 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ t < (bs.getD (j + 1) default).terms.size ∧
    g 1001 = off (tq (j + 1)) (48 * (bs.getD (j + 1) default).terms.size)

/-- The ghosts `DeltaC` reads. -/
def deltaCG : List Nat := winCG ++ [1001, 1013, 1024]

theorem DeltaC.keep {L1 Lf : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat}
    (h : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) (hg : ∀ q ∈ deltaCG, g' q = g q)
    (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2) (h1 : ∀ q, InBlk L1 q → d'.dmem.get? q = d.dmem.get? q)
    (hf : ∀ q, InBlk Lf q → d'.dmem.get? q = d.dmem.get? q) :
    DeltaC bks L1 Lf g' d' w i Ln ns p ks cap xs bs tq j t := by
  obtain ⟨hW, h13, h24, ht, h01⟩ := h
  exact ⟨hW.keep (fun q hq => hg q (List.mem_append_left _ hq)) hnw h1 hf,
    by rw [hg 1013 (by simp [deltaCG]), hg 1020 (by simp [deltaCG, winCG, gsG']), h13],
    (hg 1024 (by simp [deltaCG])).trans h24, ht, (hg 1001 (by simp [deltaCG])).trans h01⟩

/-- **The delta's `Vec`** holding `ts`: its terms (`DeltaT`, capacity 1034, buffer 1035), their count at `288(%rsp)`
(1036). -/
def DeltaV (Ld : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (ts : Array Term) : Prop :=
  DeltaT Ld d.dmem (g 1035) (g 1034).toNat ts ∧ g 1036 = BitVec.ofNat 64 ts.size

/-! ## Kits for the edges -/

/-- The ghosts an edge's `σ` does not set keep their values. -/
theorem keepG [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (env : Env) {qs : List Nat} (h : qs.all (fun q => !(σl.map Prod.fst).contains q) = true) :
    ∀ q ∈ qs, gOf (sigmaOf A B Sy) env q = env.vars q := fun q hq => by
  have hn := List.all_eq_true.mp h q hq
  rw [gOf_sv hσ]
  refine sv_eval_of (fun x hx he => ?_) env
  have hm : q ∈ σl.map Prod.fst := he ▸ List.mem_map_of_mem hx
  exact absurd hn (by simp [hm])

/-- A block of the three lists `Ld ++ Lf ++ L1`. -/
theorem inBlk3 {Ld Lf L1 : List (BitVec 64 × Nat)} {q : BitVec 64} :
    (InBlk Ld q ∨ InBlk Lf q ∨ InBlk L1 q) → InBlk (Ld ++ Lf ++ L1) q := by
  rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩) <;> exact ⟨x, by simp [hx], h1, h2⟩

/-- **The loop's context and the delta's terms kept**, across a step that keeps the ghosts they read and the blocks'
bytes. -/
theorem DeltaC.keepT {Ld Lf L1 : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat} {ts : Array Term}
    (hC : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) (hD : DeltaT Ld d.dmem (g 1035) (g 1034).toNat ts)
    (hg : ∀ q ∈ deltaCG ++ [1034, 1035], g' q = g q) (hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk (Ld ++ Lf ++ L1) q → d'.dmem.get? q = d.dmem.get? q) :
    DeltaC bks L1 Lf g' d' w i Ln ns p ks cap xs bs tq j t ∧ DeltaT Ld d'.dmem (g' 1035) (g' 1034).toNat ts := by
  refine ⟨hC.keep (fun q hq => hg q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
    (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq)))), ?_⟩
  rw [hg 1035 (by simp), hg 1034 (by simp)]
  exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq))

/-- `DeltaV` kept, as `DeltaC.keepT`, `288(%rsp)` too. -/
theorem DeltaC.keepV {Ld Lf L1 : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat} {ts : Array Term}
    (hC : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) (hD : DeltaV Ld g d ts)
    (hg : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q) (hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk (Ld ++ Lf ++ L1) q → d'.dmem.get? q = d.dmem.get? q) :
    DeltaC bks L1 Lf g' d' w i Ln ns p ks cap xs bs tq j t ∧ DeltaV Ld g' d' ts := by
  obtain ⟨h1, h2⟩ := hC.keepT hD.1 (fun q hq => hg q (by
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (by simp at h ⊢; omega))) hnw hk
  exact ⟨h1, h2, (hg 1036 (by simp)).trans hD.2⟩

/-- **A cut with one region from 7** (ghost `jr`, `n` bytes), within a block of `L`. -/
theorem reg1 {B : Cut2} {jr n : Nat} (hrs : B.rs = rsF ++ [(jr, n)]) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hin : InL L (g jr) n) :
    (∀ r b m, 7 ≤ r → (B.regions g)[r]? = some (b, m) → ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + m ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b m b2 m2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, m) →
        (B.regions g)[r2]? = some (b2, m2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b m b2 m2) := by
  have hl : B.rs.length = 8 := by rw [hrs]; rfl
  refine ⟨fun r b m h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
    absurd ((only7 hl h7 hb1).trans (only7 hl h72 hb2).symm) hne⟩
  obtain rfl := only7 hl h7 hb
  rw [region7 hrs, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact hin

/-- **A cut with no region from 7.** -/
theorem reg0 {B : Cut2} (hrs : B.rs = rsF ++ []) {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} :
    (∀ r b m, 7 ≤ r → (B.regions g)[r]? = some (b, m) → ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + m ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b m b2 m2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, m) →
        (B.regions g)[r2]? = some (b2, m2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b m b2 m2) := by
  have hl : B.rs.length = 7 := by rw [hrs]; rfl
  exact ⟨fun r b m h7 hb => (no_new hl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl h7 hb).elim⟩

/-- The alias `RBX + RAX` (ghosts `ja`, `jb`) of region 7. -/
theorem alias_add [Host] {B : Cut2} {ja jb jr n : Nat} (hrs : B.rs = rsF ++ [(jr, n)])
    (hal : B.aliases = [(Sym.bin .add .W64 (.var ja) (.var jb), 7, 0)]) {g : Nat → BitVec 64} {k : Nat}
    {d : MachineData} (he : g jr = g ja + g jb) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g ja) (g jb) = (B.envAt k g d).base 7 + BitVec.ofInt 64 0
  rw [Env.base_eq (region7 hrs g), he, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
  exact (BitVec.add_zero _).symm

/-- **An entry of the delta's terms**, `e` below the capacity: within the block `Ld`. -/
theorem DeltaT.entry {Ld : List (BitVec 64 × Nat)} {d : DataMem} {tp : BitVec 64} {tc : Nat} {ts : Array Term}
    (h : DeltaT Ld d tp tc ts) (hnw : ∀ x ∈ Ld, NoWrap x.1 x.2) {e : Nat} (he : e < tc) :
    InL Ld (off tp (48 * e)) 48 := by
  obtain ⟨-, -, hb, -⟩ := h
  rcases hb with ⟨h0, -⟩ | ⟨-, rfl, -⟩
  · omega
  · have := hnw _ (List.mem_singleton_self _)
    unfold NoWrap at this
    dsimp only at this
    exact ⟨_, List.mem_singleton_self _, by dsimp only; rw [off_toNat (by omega)]; omega,
      by dsimp only; rw [off_toNat (by omega)]; omega⟩

/-- **Term `t` of `group[j + 1]`** in memory, in a block of `L1`. -/
theorem DeltaC.term {L1 Lf : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat}
    (h : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) :
    TermAt d.dmem (off (tq (j + 1)) (48 * t)) (uT bs j t) ∧ InL L1 (off (tq (j + 1)) (48 * t)) 48 := by
  obtain ⟨⟨hG, -, -, -, hj, -, -⟩, -, -, ht, -⟩ := h
  have hj1 : j + 1 < bs.length := hj
  obtain ⟨hlb, -, -, hti, htw⟩ := hG.2.1.2 (j + 1) hj1
  rw [← getD_lt default hj1] at hlb hti htw
  have hu : uT bs j t = (bs.getD (j + 1) default).terms[t] := by
    unfold uT Array.getD
    exact dite_eq_left ht
  refine ⟨hu ▸ hlb.1.2 t ht, ?_⟩
  obtain ⟨x, hx, h1, h2⟩ := hti (by omega)
  unfold NoWrap at htw
  exact ⟨x, hx, by rw [off_toNat (by omega)]; omega, by rw [off_toNat (by omega)]; omega⟩

/-! ## The facts -/

/-- **Term `t`** (2034): the delta's terms `dts bs j t` (`DeltaV`), their buffer also in RBX (31), their count in R13
(32); region 7 (117) at term `t`. -/
def Q2034 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧
    DeltaV Ld g d (dts bs j t) ∧ g 32 = g 1036 ∧ g 31 = g 1035 ∧ g 117 = off (tq (j + 1)) (48 * t)

/-- **The search's entry `e`** for term `t` (`u`), its source's tag `τ` (2102 a column, 2118 a product, 2057 the
index): region 7 (118) at entry `e`; the buffer in RBX (40), `e` (32), `48 e` (41), the count (35), `48` times it
(31); the term's address (36), tag (34), fields (37, 33), its coefficient in frame slots (`CoefG`); none of the
entries before `e` of its source. -/
def SrchQ (bks : List LeafBlock) (i j t e : Nat) (τ : Nat) (L : List (BitVec 64 × Nat)) (g : Nat →
    BitVec 64) (d : MachineData) : Prop :=
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧ DeltaV Ld g d (dts bs j t) ∧ tagOf (uT bs j t).1 = τ ∧
    CoefG g (uT bs j t).2 ∧ SrcW (g 34) (g 37) (g 33) (uT bs j t).1 ∧ g 36 = off (tq (j + 1)) (48 * t) ∧
    g 40 = g 1035 ∧ g 35 = BitVec.ofNat 64 (dts bs j t).size ∧ g 31 = BitVec.ofNat 64 (48 * (dts bs j t).size) ∧
    e < (dts bs j t).size ∧ g 32 = BitVec.ofNat 64 e ∧ g 41 = BitVec.ofNat 64 (48 * e) ∧
    g 118 = off (g 1035) (48 * e) ∧ ∀ k (hk : k < (dts bs j t).size), k < e → (dts bs j t)[k].1 ≠ (uT bs j t).1

def Q2102 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
        Prop := fun _ L g d => SrchQ bks i j t e 0 L g d
def Q2118 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
        Prop := fun _ L g d => SrchQ bks i j t e 1 L g d
def Q2057 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
        Prop := fun _ L g d => SrchQ bks i j t e 2 L g d

/-- **Entry `e` not of term `t`'s source** (2097 a column, 2113 a product): the registers moved on by one: `48` times
the count (31), the buffer (32), `e` (33), `48 e` (34), the term's fields (39, 35), tag (36), address (38), the count
(37); none of the entries to `e` of its source. -/
def NextQ (bks : List LeafBlock) (i j t e : Nat) (τ : Nat) (L : List (BitVec 64 × Nat)) (g : Nat →
    BitVec 64) (d : MachineData) : Prop :=
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧ DeltaV Ld g d (dts bs j t) ∧ tagOf (uT bs j t).1 = τ ∧
    CoefG g (uT bs j t).2 ∧ SrcW (g 36) (g 39) (g 35) (uT bs j t).1 ∧ g 38 = off (tq (j + 1)) (48 * t) ∧
    g 32 = g 1035 ∧ g 37 = BitVec.ofNat 64 (dts bs j t).size ∧ g 31 = BitVec.ofNat 64 (48 * (dts bs j t).size) ∧
    e < (dts bs j t).size ∧ g 33 = BitVec.ofNat 64 e ∧ g 34 = BitVec.ofNat 64 (48 * e) ∧
    ∀ k (hk : k < (dts bs j t).size), k ≤ e → (dts bs j t)[k].1 ≠ (uT bs j t).1

def Q2097 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
        Prop := fun _ L g d => NextQ bks i j t e 0 L g d
def Q2113 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
        Prop := fun _ L g d => NextQ bks i j t e 1 L g d

/-- **Term `t` new** (2064, 2069, 2070, 2075): no entry of its source; its coefficient in frame slots, its address,
its source's words (tag, at `8`, at `16` in the ghosts `pa`, `pt`, `p8`, `p16`); the count in ghost `pn`. -/
def NewQ (bks : List LeafBlock) (i j t : Nat) (pa pt p8 p16 pn : Nat) (L : List (BitVec 64 × Nat)) (g : Nat →
    BitVec 64) (d : MachineData) : Prop :=
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧
    DeltaV Ld g d (dts bs j t) ∧ CoefG g (uT bs j t).2 ∧ SrcW (g pt) (g p8) (g p16) (uT bs j t).1 ∧
    g pa = off (tq (j + 1)) (48 * t) ∧ g pn = BitVec.ofNat 64 (dts bs j t).size ∧
    ∀ k (hk : k < (dts bs j t).size), (dts bs j t)[k].1 ≠ (uT bs j t).1

/-- **The push of term `t`** (2064): new; the buffer in RBX (31), the count in R13 (34), the term's address (35), tag
(33), fields (36, 32). -/
def Q2064 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  NewQ bks i j t 35 33 36 32 34 L g d ∧ g 31 = g 1035

/-- **`grow_one` on the full `Vec`** (2069): as at 2064, the `Vec`'s address in RDI (31), the count its capacity. -/
def Q2069 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  NewQ bks i j t 35 33 36 32 34 L g d ∧ g 31 = g 17 + BitVec.ofNat 64 280 ∧ g 1034 = g 34

/-- **Room for term `t`** (2070): the `Vec` grown, the count below its capacity; the term's fields (35, 31), tag
(32), address (34), the count (33). -/
def Q2070 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  NewQ bks i j t 34 32 35 31 33 L g d ∧ (g 33).toNat < (g 1034).toNat

/-- **Term `t`'s slot** (2075): as at 2070, the buffer in RBX (40), `48` times the count (41), region 7 (119) the
slot past the entries. -/
def Q2075 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  NewQ bks i j t 34 32 35 31 33 L g d ∧ (g 33).toNat < (g 1034).toNat ∧ g 40 = g 1035 ∧
    g 41 = BitVec.ofNat 64 (48 * (g 33).toNat) ∧ g 119 = off (g 1035) (48 * (g 33).toNat)

/-- **Term `t` added** (2085): the delta's terms `dts bs j (t + 1)` (`DeltaT`); the buffer in RBX (31), their count in
R13 (32), term `t`'s address in R14 (33). -/
def Q2085 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧
    DeltaT Ld d.dmem (g 1035) (g 1034).toNat (dts bs j (t + 1)) ∧ g 31 = g 1035 ∧
    g 32 = BitVec.ofNat 64 (dts bs j (t + 1)).size ∧ g 33 = off (tq (j + 1)) (48 * t)

/-- **The count stored** (2087): as at 2085, the count also at `288(%rsp)` (1036). -/
def Q2087 (bks : List LeafBlock) (i j t : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧
    DeltaV Ld g d (dts bs j (t + 1)) ∧ g 31 = g 1035 ∧ g 32 = g 1036 ∧ g 33 = off (tq (j + 1)) (48 * t)

/-- **Entry `e` of term `t`'s source** (2128), its first: region 7 (119) at it; the buffer in RBX (40), `48 e` (41),
the count in R13 (31), the term's address in R14 (32). -/
def Q2128 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧ DeltaV Ld g d (dts bs j t) ∧
    CoefG g (uT bs j t).2 ∧ g 32 = off (tq (j + 1)) (48 * t) ∧ g 40 = g 1035 ∧
    g 31 = BitVec.ofNat 64 (dts bs j t).size ∧ ∃ he : e < (dts bs j t).size, g 41 = BitVec.ofNat 64 (48 * e) ∧
    g 119 = off (g 1035) (48 * e) ∧ (dts bs j t)[e].1 = (uT bs j t).1 ∧
    ∀ k (hk : k < (dts bs j t).size), k < e → (dts bs j t)[k].1 ≠ (uT bs j t).1

/-- **Entry `e`'s sum zero** (2151): `swap_remove(e)` next, the delta's terms `ts` (`dts bs j t` with entry `e`'s
coefficient zero), `dts bs j (t + 1)` its `swap_remove(e)`; region 7 (124) the last entry; entry `e`'s address in RAX
(43), `48` times the count less one in RCX (42); the buffer in RBX (40), the count less one in R13 (31), term `t`'s
address in R14 (32). -/
def Q2151 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1 ts, L = Ld ++ Lf ++ L1 ∧
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧ DeltaT Ld d.dmem (g 1035) (g 1034).toNat ts ∧
    ts.size = (dts bs j t).size ∧ dts bs j (t + 1) = swapRemove ts e ∧ g 32 = off (tq (j + 1)) (48 * t) ∧
    g 40 = g 1035 ∧ e < ts.size ∧ g 31 = BitVec.ofNat 64 (ts.size - 1) ∧
    g 42 = BitVec.ofNat 64 (48 * (ts.size - 1)) ∧ g 43 = off (g 1035) (48 * e) ∧
    g 124 = off (g 1035) (48 * (ts.size - 1))

/-- The ghosts of the last entry's words at 2153 (MM0's first two lanes, MM1's): `0` to `5`. -/
def lastG : Nat → Nat
  | 0 => 50
  | 1 => 51
  | 2 => 52
  | 3 => 53
  | 4 => 56
  | _ => 57

/-- **The last entry read** (2153): as at 2151, its bytes those of the ghosts `lastG` (MM0, MM1); region 7 (125)
entry `e`; the buffer in RBX (31), the count less one in R13 (32), term `t`'s address in R14 (33). -/
def Q2153 (bks : List LeafBlock) (i j t e : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1 ts, L = Ld ++ Lf ++ L1 ∧
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t ∧ DeltaT Ld d.dmem (g 1035) (g 1034).toNat ts ∧
    ts.size = (dts bs j t).size ∧ dts bs j (t + 1) = swapRemove ts e ∧ g 33 = off (tq (j + 1)) (48 * t) ∧
    g 31 = g 1035 ∧ e < ts.size ∧ g 32 = BitVec.ofNat 64 (ts.size - 1) ∧ g 125 = off (g 1035) (48 * e) ∧
    ∀ o < 48, d.dmem.get? (off (g 1035) (48 * (ts.size - 1)) + BitVec.ofNat 64 o) =
      some (Sym.byteOf (g (lastG (o / 8))) (o % 8))

/-- **Window `j`'s delta done** (2168): its terms the delta's (`DeltaT`, buffer in RBX (31), capacity in R12 (33)),
their count in R13 (34); `group[j + 1]`'s address in RDX (32); region 7 (120) the next pair's slot, also at
`104(%rsp)` (1013). -/
def Q2168 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 33).toNat ((bs.getD j default).delta (bs.getD (j + 1) default)).terms ∧
    g 34 = BitVec.ofNat 64 ((bs.getD j default).delta (bs.getD (j + 1) default)).terms.size ∧
    g 32 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ g 120 = off (g 1020) (8 * (j + 1)) ∧ g 1013 = g 120

end

end ProverAsm.Bus.X64.Balance.Steps
