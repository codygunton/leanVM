module

public import ProverX64V3Clmul.Whir.FnWalk.Edges

/-!
# The numbers in a walk's state

- `numE`: a symbolic value as a place, a ghost plus a number, where some ghosts are known (`kn`). `numE_eval`: it is the value.
- `xbits`: a value as the sum of words of a region, each where a bit of a ghost is set. `xbits_eval`: it is the value.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The place `p`: a number (`p.1 = 0`), or the ghost `p.1` plus a number. -/
def place (g : Nat → BitVec 64) (p : Nat × BitVec 64) : BitVec 64 := (if p.1 = 0 then 0 else g p.1) + p.2

mutual
/-- **A symbolic value as a place.** -/
def numE (kn : Nat → Option (Nat × BitVec 64)) : Sym → Option (Nat × BitVec 64)
  | .lit n => some (0, BitVec.ofNat 64 n)
  | .var i => if i = 0 then none else some ((kn i).getD (i, 0))
  | .bin op w a b => match numE kn a, numE kn b with
    | some (0, x), some (0, y) => some (0, op.apply w x y)
    | some (i, x), some (j, y) => match op, w with
      | .add, .W64 => if j = 0 then some (i, x + y) else if i = 0 then some (j, x + y) else none
      | .sub, .W64 => if j = 0 then some (i, x - y) else if i = j then some (0, x - y) else none
      | _, _ => none
    | _, _ => none
  | .un op w a => match numE kn a with
    | some (0, x) => some (0, op.apply w x)
    | _ => none
  | .ite c a b => match boolE kn c with
    | some true => numE kn a
    | some false => numE kn b
    | none => none
  | _ => none
def boolE (kn : Nat → Option (Nat × BitVec 64)) : SBool → Option Bool
  | .lit b => some b
  | .not c => (boolE kn c).map (!·)
  | .and a b => match boolE kn a, boolE kn b with
    | some x, some y => some (x && y)
    | _, _ => none
  | .or a b => match boolE kn a, boolE kn b with
    | some x, some y => some (x || y)
    | _, _ => none
  | .cmp op w a b => match numE kn a, numE kn b with
    | some (0, x), some (0, y) => some (op.apply w x y)
    | _, _ => none
  | _ => none
end

/-- The values of the ghosts `js` under `σ` are the places `f`. -/
def numsOk (kn : Nat → Option (Nat × BitVec 64)) (σ : List (Nat × Sym)) (f : List (Nat × Nat × Nat)) : Bool :=
  f.all fun q ↦ numE kn (sv σ q.1) == some (q.2.1, BitVec.ofNat 64 q.2.2)

/-- Word `j` of region `r`, where bit `j` of `b` is set. -/
def bitW [Kraken.Labels] (env : Env) (r : Nat) (b : BitVec 64) (j : Nat) : BitVec 64 := if b.getLsbD j then env.load r (8 * j) 8 else 0
/-- The sum of the words `l`. -/
def sumW [Kraken.Labels] (env : Env) (r : Nat) (b : BitVec 64) (l : List Nat) : BitVec 64 := l.foldr (fun j a ↦ bitW env r b j ^^^ a) 0

/-- **The words that a value sums**: each where its bit of the ghost `i` is set. On the path `cs` a bit may be known. -/
def xbits (cs : List (SBool × Bool)) (r i : Nat) : Sym → Option (List Nat)
  | .lit 0 => some []
  | .bin .xor .W64 a b => match xbits cs r i a, xbits cs r i b with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) => if a == b then xbits cs r i a else none
  | .ite (.msb .W64 (.bin .shl .W64 (.bin .shr .W64 (.var i') (.lit j)) (.lit 63))) (.load r' o 8) (.lit 0) =>
    if i' == i && r' == r && o == 8 * j && Nat.blt j 64 then some [j] else none
  | .load r' o 8 => if r' == r && o % 8 == 0 && cs.contains (.not (.cmp .bit .W64 (.var i) (.lit (o / 8))), false) then some [o / 8] else none
  | _ => none

/-- On the path `cs`, `e` is the sum of the words of region `r` below `n` whose bits of the ghost `i` are set. -/
def rowSum (cs : List (SBool × Bool)) (r i n : Nat) (e : Sym) : Bool := match xbits cs r i e with
  | some l => (l ++ (List.range n).filter fun j ↦ cs.contains (.not (.cmp .bit .W64 (.var i) (.lit j)), true)).isPerm (List.range n)
  | none => false

end

public section

variable [Kraken.Labels] {env : Env} {kn : Nat → Option (Nat × BitVec 64)}

omit [Kraken.Labels] in
theorem place0 (g : Nat → BitVec 64) (x : BitVec 64) : place g (0, x) = x := by simp [place]

omit [Kraken.Labels] in
private theorem add_sub_add (z x y : BitVec 64) : z + x - (z + y) = x - y := by bv_omega

mutual
theorem numE_eval (hk : ∀ i p, kn i = some p → env.vars i = place env.vars p) : ∀ (e : Sym) (p : Nat × BitVec 64), numE kn e = some p → e.eval env = place env.vars p
  | .lit n, p, h => by
    simp only [numE, Option.some.injEq] at h
    subst h; rw [place0]; rfl
  | .var i, p, h => by
    simp only [numE] at h
    split at h
    · cases h
    · rename_i hi
      cases hi' : kn i with
      | none => rw [hi'] at h; cases h; simp [place, hi, Sym.eval]
      | some q => rw [hi'] at h; cases h; exact hk i _ hi'
  | .bin op w a b, p, h => by
    simp only [numE] at h
    split at h
    · rename_i x y ha hb
      cases h
      have ha := numE_eval hk a _ ha
      have hb := numE_eval hk b _ hb
      rw [place0] at ha hb ⊢
      show op.apply w _ _ = _
      rw [ha, hb]
    · rename_i i x j y _ ha hb
      have ha := numE_eval hk a _ ha
      have hb := numE_eval hk b _ hb
      split at h
      · show BinOp.apply .add .W64 _ _ = _
        rw [ha, hb]
        simp only [BinOp.apply, low_W64, ext_W64]
        split at h
        · rename_i hj; cases h; subst hj; rw [place0]; simp only [place]; rw [BitVec.add_assoc]
        · split at h
          · rename_i hi; cases h; subst hi; rw [place0]; simp only [place]; rw [← BitVec.add_assoc, BitVec.add_comm x, BitVec.add_assoc]
          · cases h
      · show BinOp.apply .sub .W64 _ _ = _
        rw [ha, hb]
        simp only [BinOp.apply, low_W64, ext_W64]
        split at h
        · rename_i hj; cases h; subst hj; rw [place0]; simp only [place]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · split at h
          · rename_i hi; cases h; subst hi; rw [place0]; simp only [place]; exact add_sub_add _ x y
          · cases h
      · cases h
    · cases h
  | .un op w a, p, h => by
    simp only [numE] at h
    split at h
    · rename_i x ha
      cases h
      have ha := numE_eval hk a _ ha
      rw [place0] at ha ⊢
      show op.apply w _ = _
      rw [ha]
    · cases h
  | .ite c a b, p, h => by
    simp only [numE] at h
    split at h
    · rename_i hc; show (if c.eval env = true then _ else _) = _; rw [boolE_eval hk c _ hc]; exact numE_eval hk a _ h
    · rename_i hc; show (if c.eval env = true then _ else _) = _; rw [boolE_eval hk c _ hc]; exact numE_eval hk b _ h
    · cases h
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by
    simp only [numE] at h; cases h
theorem boolE_eval (hk : ∀ i p, kn i = some p → env.vars i = place env.vars p) : ∀ (c : SBool) (b : Bool), boolE kn c = some b → c.eval env = b
  | .lit x, b, h => by simp only [boolE, Option.some.injEq] at h; exact h
  | .not c, b, h => by
    simp only [boolE, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    show (!c.eval env) = _; rw [boolE_eval hk c _ hx]
  | .and c d, b, h => by
    simp only [boolE] at h
    split at h
    · rename_i x y hx hy; cases h; show (c.eval env && d.eval env) = _; rw [boolE_eval hk c _ hx, boolE_eval hk d _ hy]
    · cases h
  | .or c d, b, h => by
    simp only [boolE] at h
    split at h
    · rename_i x y hx hy; cases h; show (c.eval env || d.eval env) = _; rw [boolE_eval hk c _ hx, boolE_eval hk d _ hy]
    · cases h
  | .cmp op w a d, b, h => by
    simp only [boolE] at h
    split at h
    · rename_i x y ha hb
      cases h
      have ha := numE_eval hk a _ ha
      have hb := numE_eval hk d _ hb
      rw [place0] at ha hb
      show op.apply w _ _ = _; rw [ha, hb]
    · cases h
  | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h | .flagSF, _, h | .flagOF, _, h => by simp only [boolE] at h; cases h
end

/-- A ghost of `numsOk`. -/
theorem numsOk_at (hk : ∀ i p, kn i = some p → env.vars i = place env.vars p) {σ : List (Nat × Sym)} {f : List (Nat × Nat × Nat)} (h : numsOk kn σ f = true) {j b n : Nat}
    (hj : (j, b, n) ∈ f) : gOf σ env j = place env.vars (b, BitVec.ofNat 64 n) :=
  numE_eval hk _ _ (beq_iff_eq.mp (List.all_eq_true.mp h _ hj))

/-! ## The sum of a row's words -/

theorem sumW_append {r : Nat} {b : BitVec 64} : ∀ l l' : List Nat, sumW env r b (l ++ l') = sumW env r b l ^^^ sumW env r b l'
  | [], l' => by simp [sumW]
  | j :: l, l' => by
    show bitW env r b j ^^^ sumW env r b (l ++ l') = bitW env r b j ^^^ sumW env r b l ^^^ sumW env r b l'
    rw [sumW_append l l', BitVec.xor_assoc]

theorem sumW_perm {r : Nat} {b : BitVec 64} {l l' : List Nat} (h : l.Perm l') : sumW env r b l = sumW env r b l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => show _ ^^^ _ = _ ^^^ _; rw [show List.foldr _ _ _ = sumW env r b _ from rfl, ih]; rfl
  | swap x y l => show _ ^^^ (_ ^^^ _) = _ ^^^ (_ ^^^ _); ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Words whose bits are clear add nothing. -/
theorem sumW_zero {r : Nat} {b : BitVec 64} : ∀ l : List Nat, (∀ j ∈ l, b.getLsbD j = false) → sumW env r b l = 0
  | [], _ => rfl
  | j :: l, h => by
    show bitW env r b j ^^^ sumW env r b l = 0
    rw [sumW_zero l fun i hi ↦ h i (List.mem_cons_of_mem _ hi), bitW, h j List.mem_cons_self]; simp

omit [Kraken.Labels] in
theorem halves64 (y : BitVec 64) : BinOp.apply .or .W64 (UnOp.apply .trunc .W32 y) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 y (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = y := by
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  show (y.setWidth 32).setWidth 64 ||| (y >>> 32) <<< 32 = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32 <;> simp [h, hi]
  rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

omit [Kraken.Labels] in
theorem topBit (y : BitVec 64) {j : Nat} (hj : j < 64) :
    (low .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 y (BitVec.ofNat 64 j)) (BitVec.ofNat 64 63))).msb = y.getLsbD j := by
  simp only [BinOp.apply, low_W64, ext_W64]
  have e : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
    have : (low .W8 (BitVec.ofNat 64 j)).toNat = j := by
      show ((BitVec.ofNat 64 j).setWidth 8).toNat = j
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    show (low .W8 (BitVec.ofNat 64 j)).toNat &&& 63 = j
    rw [this, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [e, show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, BitVec.msb_eq_getLsbD_last]
  simp

omit [Kraken.Labels] in
theorem bitTest (y : BitVec 64) {j : Nat} (hj : j < 64) : CmpOp.apply .bit .W64 y (BitVec.ofNat 64 j) = y.getLsbD j := by
  show (low .W64 y).getLsbD ((low .W64 (BitVec.ofNat 64 j)).toNat % 64) = _
  rw [low_W64, low_W64, BitVec.toNat_ofNat, show j % 2 ^ 64 % 64 = j by omega]

/-- **A value by its words.** -/
theorem xbits_eval {cs : List (SBool × Bool)} (hcs : ∀ q ∈ cs, q.1.eval env = q.2) {r i : Nat} (e : Sym) :
    ∀ l, xbits cs r i e = some l → (∀ j ∈ l, j < 64) → e.eval env = sumW env r (env.vars i) l := by
  fun_induction xbits cs r i e with
  | case1 => intro l h _; cases h; rfl
  | case2 a b x y hb ha iha ihb =>
    intro l h hl; cases h
    rw [sumW_append, ← iha _ ha fun j hj ↦ hl j (List.mem_append_left _ hj), ← ihb _ hb fun j hj ↦ hl j (List.mem_append_right _ hj)]
    show BinOp.apply .xor .W64 _ _ = _
    exact ChunkWalk.xor64 ..
  | case3 => intro l h; cases h
  | case4 a b hab ih =>
    intro l h hl
    obtain rfl := eq_of_beq hab
    rw [← ih l h hl]; exact halves64 _
  | case5 => intro l h; cases h
  | case6 i' j r' o hh =>
    intro l h _; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hj⟩ := hh
    show (if (low .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (env.vars i') (BitVec.ofNat 64 j)) (BitVec.ofNat 64 63))).msb = true then _ else BitVec.ofNat 64 0) =
      bitW env r' (env.vars i') j ^^^ 0
    rw [topBit _ (Nat.le_of_ble_eq_true hj), bitW]; simp; rfl
  | case7 => intro l h; cases h
  | case8 r' o hh =>
    intro l h hl; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨rfl, ho⟩, hc⟩ := hh
    have h1 := hcs _ (by simpa using hc)
    have hj := hl _ List.mem_cons_self
    have h1 : (!CmpOp.apply .bit .W64 (env.vars i) (BitVec.ofNat 64 (o / 8))) = false := h1
    rw [bitTest _ hj] at h1
    show env.load r' o 8 = bitW env r' (env.vars i) (o / 8) ^^^ 0
    rw [bitW, show (env.vars i).getLsbD (o / 8) = true by simpa using h1, show 8 * (o / 8) = o by omega]; simp
  | case9 => intro l h; cases h
  | case10 => intro l h; cases h

/-- **The sum of a row's words.** -/
theorem rowSum_eval {cs : List (SBool × Bool)} (hcs : ∀ q ∈ cs, q.1.eval env = q.2) {r i n : Nat} (hn : n ≤ 64) {e : Sym} (h : rowSum cs r i n e = true) :
    e.eval env = sumW env r (env.vars i) (List.range n) := by
  unfold rowSum at h
  split at h
  · rename_i l hl
    have hp := List.isPerm_iff.mp h
    have hlt : ∀ j ∈ l, j < 64 := fun j hj ↦ by have := List.mem_range.mp (hp.subset (List.mem_append_left _ hj)); omega
    rw [xbits_eval hcs e l hl hlt, ← sumW_perm hp, sumW_append, sumW_zero (List.filter _ _) fun j hj ↦ ?_]
    · exact BitVec.xor_zero.symm
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hj
      have h1 := List.mem_range.mp h1
      have h3 : (!CmpOp.apply .bit .W64 (env.vars i) (BitVec.ofNat 64 j)) = true := hcs (.not (.cmp .bit .W64 (.var i) (.lit j)), true) (by simpa using h2)
      rw [bitTest _ (by omega)] at h3
      simpa using h3
  · cases h

end

end ProverX64V3Clmul.Whir.FnWalk
