module

public import Elf.X64.Sym.Cfg.AccRo
import ProverAsm.Heavy

/-!
# A walk that does not read a part of a region

A walk's accesses are known by region: it may read each byte of each region of its environment. A `Once` word is a
field of a header that code reads at other fields, and no footprint may hold the word while a call on it is open. So the
header's region is cut in two: `Gap` names a region `r` of `sz` bytes and its bytes `lo` to `hi`, which the walk does
not read. The walk runs with region `r` of `lo` bytes and a new region `N` for the bytes from `hi` on. The code still
computes its addresses from `r`'s base, so the offsets `os` it loads at are aliases into `N` (`Gap.split`). Its leaves
are then put back in the terms of the one region (`Gap.leaf`). `runGap` has the leaves of `run` where the walk goes
through.

- `gapS_eval`: a value over the cut regions is its translation's over the one region;
- `Match.toGap`, `Match.ofGap`: a machine that a state describes, from the one form to the other;
- `run_reachesGap`, `walk_thenGap`, `At2.walkGap`, `panic_walkGap`: `run_reachesRo` and its uses, with no access of a
  byte of the gap (`Gap.In`).

The regions `g.ro` are read-only for the walk. They hold `r` and `N`, so the walk writes to neither.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- Region `r` of `sz` bytes without its bytes `lo` to `hi`: `N` is the index of the region for the bytes from `hi` on,
`os` the offsets of the loads there, `ro` the regions that the walk may not write. -/
structure Gap where
  r : Nat
  lo : Nat
  hi : Nat
  sz : Nat
  N : Nat
  os : List Nat
  ro : List Nat

mutual
/-- A value over the cut regions, over the one region. -/
def gapS (g : Gap) : Sym → Sym
  | .lit n => .lit n
  | .reg r => .reg r
  | .var i => .var i
  | .ptr r o => if r = g.N then .ptr g.r (o + (g.hi : Int)) else .ptr r o
  | .label l => .label l
  | .load r o n => if r = g.N then .load g.r (g.hi + o) n else .load r o n
  | .loadx r o i n => if r = g.N then .loadx g.r (g.hi + o) (gapS g i) n else .loadx r o (gapS g i) n
  | .retAddr => .retAddr
  | .vreg r j => .vreg r j
  | .bin op w a c => .bin op w (gapS g a) (gapS g c)
  | .un op w a => .un op w (gapS g a)
  | .tern op w a c d => .tern op w (gapS g a) (gapS g c) (gapS g d)
  | .ite c a d => .ite (gapB g c) (gapS g a) (gapS g d)

/-- A boolean over the cut regions, over the one region. -/
def gapB (g : Gap) : SBool → SBool
  | .lit c => .lit c
  | .not c => .not (gapB g c)
  | .and c d => .and (gapB g c) (gapB g d)
  | .or c d => .or (gapB g c) (gapB g d)
  | .beq c d => .beq (gapB g c) (gapB g d)
  | .ite c d e => .ite (gapB g c) (gapB g d) (gapB g e)
  | .cmp op w a c => .cmp op w (gapS g a) (gapS g c)
  | .msb w a => .msb w (gapS g a)
  | .flagCF => .flagCF
  | .flagZF => .flagZF
  | .flagSF => .flagSF
  | .flagOF => .flagOF
end

/-- A write with its value over the one region. -/
def Gap.wr (g : Gap) (w : Write) : Write := { w with v := gapS g w.v }

/-- Flags over the one region. -/
def Gap.fl (g : Gap) (f : SFlags) : SFlags :=
  ⟨f.cf.map (gapB g), f.zf.map (gapB g), f.sf.map (gapB g), f.of.map (gapB g)⟩

/-- A state with its values over the one region. -/
def Gap.st (g : Gap) (S : SState) : SState :=
  { S with
    regs := S.regs.map (Option.map (gapS g))
    flags := g.fl S.flags
    mem := S.mem.map g.wr
    bounds := S.bounds.map fun p => (gapS g p.1, p.2)
    known := S.known.map g.wr }

/-- A state with region `r` cut in two, the loads at `os` aliases into the second part. -/
def Gap.split (g : Gap) (S : SState) : SState :=
  { S with
    regions := S.regions.set g.r g.lo ++ [g.sz - g.hi]
    aliases := g.os.map fun o : Nat => (.ptr g.r (o : Int), g.N, (o : Int) - (g.hi : Int))
    roRegions := g.ro }

/-- A state over the cut regions, over `S0`'s. -/
def Gap.join (g : Gap) (S0 S : SState) : SState :=
  { g.st S with regions := S0.regions, aliases := [], roRegions := S0.roRegions, vregs := [], roBytes := S0.roBytes }

/-- A stop over the one region. -/
def Gap.stop (g : Gap) : Stop → Stop
  | .callAt t i => .callAt (gapS g t) i
  | .jmpAt t => .jmpAt (gapS g t)
  | .ret a => .ret (gapS g a)
  | .at i => .at i
  | .call l i => .call l i
  | .out l => .out l
  | .stuck i => .stuck i

/-- A leaf over the cut regions, over `S0`'s. -/
def Gap.leaf (g : Gap) (S0 : SState) (lf : Leaf) : Leaf :=
  ⟨lf.conds.map fun p => (gapB g p.1, p.2), g.join S0 lf.S, g.stop lf.stop⟩

/-- No write to either part of region `r`; no label and no known bytes at `N`. -/
def Gap.ok (g : Gap) (S : SState) : Bool :=
  S.mem.all (fun w => decide (w.r ≠ g.r ∧ w.r ≠ g.N)) && S.labels.all (fun p => decide (p.2 ≠ g.N)) &&
    S.known.all (fun w => decide (w.r ≠ g.N))

/-- And a state that can be cut: it does not name `N`, and has no alias and no known vector register. -/
def Gap.okIn (g : Gap) (S : SState) : Bool :=
  g.ok S && decide (g.st S = S) && decide (S.vregs = []) && decide (S.regions.length = g.N)

/-- **The walk from `S` with region `r` cut in two**, its leaves over `S`'s regions. -/
def runGap (g : Gap) (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState)
    (fuel : Nat := 100000) : Option (List Leaf) :=
  if g.okIn S then
    (run code jt cuts i (g.split S) fuel).bind fun lv =>
      if lv.all (fun lf => g.ok lf.S) then some (lv.map (g.leaf S)) else none
  else none

/-- An environment with region `r` cut in two. -/
def Gap.env (g : Gap) (env : Env) : Env :=
  { env with
    regions := env.regions.set g.r (env.base g.r, g.lo) ++ [(env.base g.r + BitVec.ofNat 64 g.hi, g.sz - g.hi)]
    roRegions := g.ro }

/-- **`g` cuts a region of `env`**: region `r`, at `b`, writable in `env` (so apart from every other region). -/
structure Gap.Fits (g : Gap) (env : Env) (b : BitVec 64) : Prop where
  reg : env.regions[g.r]? = some (b, g.sz)
  len : env.regions.length = g.N
  lohi : g.lo ≤ g.hi
  hisz : g.hi < g.sz
  free : g.r ∉ env.roRegions
  sub : ∀ r ∈ env.roRegions, r ∈ g.ro
  rIn : g.r ∈ g.ro
  nIn : g.N ∈ g.ro

/-- **The regions of `env` are within `Rd`, but for the gap**, those writable in `g.ro` within `Wr`. -/
def Gap.In (g : Gap) (Rd Wr : BitVec 64 → Prop) (env : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    ((r = g.r → i < g.lo ∨ g.hi ≤ i) → Rd (b + BitVec.ofNat 64 i)) ∧ (r ∉ g.ro → Wr (b + BitVec.ofNat 64 i))

end

public section

section
variable {g : Gap}

theorem gap_mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {c : β} :
    ∀ {l : List (α × β)}, l.lookup a = some c → (a, c) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      rw [eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (gap_mem_of_lookup h)

/-- An optional value that a map keeps. -/
theorem gap_fix {α : Type} {f : α → α} {o : Option α} {a : α} (h : o.map f = o) (ha : o = some a) :
    o = some (f a) := by
  subst ha
  exact h.symm

theorem Gap.st_reg (S : SState) (r : Reg64) : (g.st S).reg r = (S.reg r).map (gapS g) := by
  unfold SState.reg
  show ((S.regs.map (Option.map (gapS g)))[r.idx]?).getD none = _
  rw [List.getElem?_map]
  cases S.regs[r.idx]? <;> rfl

theorem gap_findWrite (r i : Nat) : ∀ ws : List Write,
    findWrite r i (ws.map g.wr) = (findWrite r i ws).map fun p => (gapS g p.1, p.2)
  | [] => rfl
  | w :: ws => by
    have ih := gap_findWrite r i ws
    show (if w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n then some (gapS g w.v, i - w.off)
      else findWrite r i (ws.map g.wr)) = Option.map _
        (if w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n then some (w.v, i - w.off) else findWrite r i ws)
    by_cases hc : w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact ih

theorem gap_findWrite_none {r i : Nat} : ∀ {ws : List Write}, (∀ w ∈ ws, w.r ≠ r) → findWrite r i ws = none
  | [], _ => rfl
  | w :: ws, h => by
    show (if w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n then some (w.v, i - w.off) else findWrite r i ws) = none
    have hc : ¬(w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n) := fun x => h w List.mem_cons_self x.1
    rw [ite_eq_right hc]
    exact gap_findWrite_none fun w' hw' => h w' (List.mem_cons_of_mem _ hw')

theorem Gap.ok_iff {S : SState} (h : g.ok S = true) :
    (∀ w ∈ S.mem, w.r ≠ g.r) ∧ (∀ w ∈ S.mem, w.r ≠ g.N) ∧ (∀ p ∈ S.labels, p.2 ≠ g.N) ∧
      ∀ w ∈ S.known, w.r ≠ g.N := by
  unfold Gap.ok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true] at h
  exact ⟨fun w hw => (of_decide_eq_true (h.1.1 w hw)).1, fun w hw => (of_decide_eq_true (h.1.1 w hw)).2,
    fun p hp => of_decide_eq_true (h.1.2 p hp), fun w hw => of_decide_eq_true (h.2 w hw)⟩

theorem Gap.okIn_iff {S : SState} (h : g.okIn S = true) :
    g.ok S = true ∧ g.st S = S ∧ S.vregs = [] ∧ S.regions.length = g.N := by
  unfold Gap.okIn at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, of_decide_eq_true h.1.1.2, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩

end

/-! ## The regions -/

section
variable {g : Gap} {env : Env} {b : BitVec 64}

theorem Gap.Fits.lt (h : g.Fits env b) : g.r < g.N := by
  rw [← h.len]
  exact (List.getElem?_eq_some_iff.mp h.reg).1

theorem Gap.Fits.base (h : g.Fits env b) : env.base g.r = b := Env.base_eq h.reg

/-- The cut environment's regions. -/
theorem Gap.Fits.get (h : g.Fits env b) (r : Nat) : (g.env env).regions[r]? =
    if r = g.N then some (b + BitVec.ofNat 64 g.hi, g.sz - g.hi)
    else if r = g.r then some (b, g.lo) else env.regions[r]? := by
  show (env.regions.set g.r (env.base g.r, g.lo) ++
    [(env.base g.r + BitVec.ofNat 64 g.hi, g.sz - g.hi)])[r]? = _
  have hlt := h.lt
  have hlen := h.len
  rw [h.base]
  by_cases hN : r = g.N
  · rw [ite_eq_left hN, List.getElem?_append_right (by rw [List.length_set]; omega), List.length_set,
      show r - env.regions.length = 0 by omega, List.getElem?_cons_zero]
  · rw [ite_eq_right hN]
    by_cases hr : r < g.N
    · rw [List.getElem?_append_left (by rw [List.length_set]; omega), List.getElem?_set]
      by_cases e : g.r = r
      · rw [ite_eq_left e, ite_eq_left (show g.r < env.regions.length by omega), ite_eq_left e.symm]
      · have e' : ¬r = g.r := fun x => e x.symm
        rw [ite_eq_right e, ite_eq_right e']
    · have n1 : env.regions[r]? = none := List.getElem?_eq_none (by omega)
      rw [ite_eq_right (show ¬r = g.r by omega), n1]
      exact List.getElem?_eq_none
        (by rw [List.length_append, List.length_set, List.length_singleton]; omega)

theorem Gap.Fits.getN (h : g.Fits env b) :
    (g.env env).regions[g.N]? = some (b + BitVec.ofNat 64 g.hi, g.sz - g.hi) := by
  rw [h.get, ite_eq_left rfl]

theorem Gap.Fits.getR (h : g.Fits env b) : (g.env env).regions[g.r]? = some (b, g.lo) := by
  rw [h.get, ite_eq_right (Nat.ne_of_lt h.lt), ite_eq_left rfl]

theorem Gap.Fits.getO (h : g.Fits env b) {r : Nat} (hN : r ≠ g.N) (hr : r ≠ g.r) :
    (g.env env).regions[r]? = env.regions[r]? := by
  rw [h.get, ite_eq_right hN, ite_eq_right hr]

/-- A region of `env` is not at `N`. -/
theorem Gap.Fits.neN (h : g.Fits env b) {r : Nat} {x : BitVec 64 × Nat} (hr : env.regions[r]? = some x) :
    r ≠ g.N := by
  have h1 := (List.getElem?_eq_some_iff.mp hr).1
  have h2 := h.len
  omega

/-- A region of the cut environment: the second part, the first, or another one of `env`. -/
theorem Gap.Fits.cases (h : g.Fits env b) {r : Nat} {b' : BitVec 64} {n : Nat}
    (hr : (g.env env).regions[r]? = some (b', n)) :
    (r = g.N ∧ b' = b + BitVec.ofNat 64 g.hi ∧ n = g.sz - g.hi) ∨ (r = g.r ∧ b' = b ∧ n = g.lo) ∨
      (r ≠ g.N ∧ r ≠ g.r ∧ env.regions[r]? = some (b', n)) := by
  by_cases hN : r = g.N
  · rw [hN, h.getN] at hr
    cases hr
    exact .inl ⟨hN, rfl, rfl⟩
  · by_cases e : r = g.r
    · rw [e, h.getR] at hr
      cases hr
      exact .inr (.inl ⟨e, rfl, rfl⟩)
    · rw [h.getO hN e] at hr
      exact .inr (.inr ⟨hN, e, hr⟩)

theorem Gap.Fits.baseN (h : g.Fits env b) : (g.env env).base g.N = b + BitVec.ofNat 64 g.hi := Env.base_eq h.getN

theorem Gap.Fits.baseO (h : g.Fits env b) {r : Nat} (hN : r ≠ g.N) : (g.env env).base r = env.base r := by
  by_cases e : r = g.r
  · rw [e, h.base, Env.base_eq h.getR]
  · unfold Env.base
    rw [h.getO hN e]

/-- A byte of region `r` is `j` above its base. -/
theorem Gap.Fits.toNat (h : g.Fits env b) (hwf : env.WFRo) {j : Nat} (hj : j < g.sz) :
    (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
  have := hwf.noWrap _ _ _ h.reg
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A load over the cut regions. -/
theorem Gap.Fits.loadN (h : g.Fits env b) (o n : Nat) : (g.env env).load g.N o n = env.load g.r (g.hi + o) n := by
  unfold Env.load
  rw [h.baseN, h.base]
  refine congrArg (fun l => BitVec.ofInt 64 (Int.ofBytes l)) (List.map_congr_left fun i _ => ?_)
  show (env.mem0.get? _).getD 0 = _
  rw [addr_add, Nat.add_assoc]

theorem Gap.Fits.loadO (h : g.Fits env b) {r : Nat} (hN : r ≠ g.N) (o n : Nat) :
    (g.env env).load r o n = env.load r o n := by
  unfold Env.load
  rw [h.baseO hN]
  rfl

/-- The cut environment is well formed. -/
theorem Gap.Fits.wf (h : g.Fits env b) (hwf : env.WFRo) : (g.env env).WFRo := by
  have hhi := h.toNat hwf h.hisz
  have hnw := hwf.noWrap _ _ _ h.reg
  have hlo := h.lohi
  have hsz := h.hisz
  refine ⟨fun r b' n hr => ?_, fun r b' n hr i hi => ?_, fun r r' b1 b2 n1 n2 hro hne h1 h2 => ?_⟩
  · rcases h.cases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hr⟩
    · omega
    · omega
    · exact hwf.noWrap _ _ _ hr
  · show (env.mem0.get? _).isSome
    rcases h.cases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hr⟩
    · rw [addr_add]
      exact hwf.mapped _ _ _ h.reg _ (by omega)
    · exact hwf.mapped _ _ _ h.reg _ (by omega)
    · exact hwf.mapped _ _ _ hr i hi
  · have hro' : r ∉ g.ro := hro
    have hr0 : r ∉ env.roRegions := fun x => hro' (h.sub r x)
    have hrr : r ≠ g.r := fun e => hro' (e ▸ h.rIn)
    have hrN : r ≠ g.N := fun e => hro' (e ▸ h.nIn)
    rw [h.getO hrN hrr] at h1
    rcases h.cases h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, h2⟩
    · have := hwf.disjointOf r g.r _ _ _ _ hr0 hrr h1 h.reg
      omega
    · have := hwf.disjointOf r g.r _ _ _ _ hr0 hrr h1 h.reg
      omega
    · exact hwf.disjointOf r r' _ _ _ _ hr0 hne h1 h2

end

/-! ## The values -/

section
variable [Host] {g : Gap} {env : Env} {b : BitVec 64}

mutual
/-- **A value over the cut regions is its translation's over the one region.** -/
theorem gapS_eval (h : g.Fits env b) : ∀ s : Sym, (gapS g s).eval env = s.eval (g.env env)
  | .lit _ => rfl
  | .reg _ => rfl
  | .var _ => rfl
  | .label _ => rfl
  | .retAddr => rfl
  | .vreg _ _ => rfl
  | .ptr r o => by
    simp only [gapS]
    by_cases hN : r = g.N
    · rw [ite_eq_left hN, hN]
      simp only [Sym.eval]
      rw [h.baseN, h.base, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofInt 64 o)]
    · rw [ite_eq_right hN]
      simp only [Sym.eval]
      rw [h.baseO hN]
  | .load r o n => by
    simp only [gapS]
    by_cases hN : r = g.N
    · rw [ite_eq_left hN, hN]
      exact (h.loadN o n).symm
    · rw [ite_eq_right hN]
      exact (h.loadO hN o n).symm
  | .loadx r o i n => by
    have ih := gapS_eval h i
    simp only [gapS]
    by_cases hN : r = g.N
    · rw [ite_eq_left hN, hN]
      simp only [Sym.eval]
      rw [ih, h.loadN, Nat.add_assoc]
    · rw [ite_eq_right hN]
      simp only [Sym.eval]
      rw [ih, h.loadO hN]
  | .bin op w a c => by
    simp only [gapS, Sym.eval]
    rw [gapS_eval h a, gapS_eval h c]
  | .un op w a => by
    simp only [gapS, Sym.eval]
    rw [gapS_eval h a]
  | .tern op w a c d => by
    simp only [gapS, Sym.eval]
    rw [gapS_eval h a, gapS_eval h c, gapS_eval h d]
  | .ite c a d => by
    simp only [gapS, Sym.eval]
    rw [gapB_eval h c, gapS_eval h a, gapS_eval h d]

/-- A boolean over the cut regions is its translation's over the one region. -/
theorem gapB_eval (h : g.Fits env b) : ∀ c : SBool, (gapB g c).eval env = c.eval (g.env env)
  | .lit _ => rfl
  | .not c => by
    simp only [gapB, SBool.eval]
    rw [gapB_eval h c]
  | .and c d => by
    simp only [gapB, SBool.eval]
    rw [gapB_eval h c, gapB_eval h d]
  | .or c d => by
    simp only [gapB, SBool.eval]
    rw [gapB_eval h c, gapB_eval h d]
  | .beq c d => by
    simp only [gapB, SBool.eval]
    rw [gapB_eval h c, gapB_eval h d]
  | .ite c d e => by
    simp only [gapB, SBool.eval]
    rw [gapB_eval h c, gapB_eval h d, gapB_eval h e]
  | .cmp op w a c => by
    simp only [gapB, SBool.eval]
    rw [gapS_eval h a, gapS_eval h c]
  | .msb w a => by
    simp only [gapB, SBool.eval]
    rw [gapS_eval h a]
  | .flagCF => rfl
  | .flagZF => rfl
  | .flagSF => rfl
  | .flagOF => rfl
end

theorem gap_memByte (h : g.Fits env b) (ws : List Write) (r : Nat) (b' : BitVec 64) (i : Nat) :
    memByte env (ws.map g.wr) r b' i = memByte (g.env env) ws r b' i := by
  unfold memByte
  rw [gap_findWrite]
  cases findWrite r i ws with
  | none => rfl
  | some p =>
    obtain ⟨v, t⟩ := p
    show some (byteOf ((gapS g v).eval env) t) = some (byteOf (v.eval (g.env env)) t)
    rw [gapS_eval h]

theorem gap_memByte_none {ws : List Write} {r : Nat} (hw : ∀ w ∈ ws, w.r ≠ r) (b' : BitVec 64) (i : Nat) :
    memByte env ws r b' i = env.mem0.get? (b' + BitVec.ofNat 64 i) := by
  unfold memByte
  rw [gap_findWrite_none hw]

theorem gap_conds (h : g.Fits env b) : ∀ {cs : List (SBool × Bool)}, CondsOk (g.env env) cs →
    CondsOk env (cs.map fun p => (gapB g p.1, p.2))
  | [], _ => trivial
  | p :: _, hc => ⟨(gapB_eval h p.1).trans hc.1, gap_conds h hc.2⟩

/-! ## The states -/

/-- **A machine that `S` describes, over the cut regions.** -/
theorem Match.toGap {S : SState} {m : MachineData} (hm : Match env S m) (h : g.Fits env b)
    (hS : g.okIn S = true) : Match (g.env env) (g.split S) m := by
  obtain ⟨hok, hst, hv, hlen⟩ := Gap.okIn_iff hS
  obtain ⟨hw, hwN, hl, hk⟩ := Gap.ok_iff hok
  have hlt := h.lt
  have hlo := h.lohi
  have hsz := h.hisz
  have ef : g.fl S.flags = S.flags := congrArg SState.flags hst
  have emem : S.mem.map g.wr = S.mem := congrArg SState.mem hst
  have ebd : (S.bounds.map fun p => (gapS g p.1, p.2)) = S.bounds := congrArg SState.bounds hst
  have ekn : S.known.map g.wr = S.known := congrArg SState.known hst
  obtain ⟨f1, f2, f3, f4⟩ := hm.flags
  -- a byte of region `r` is the initial memory's
  have h0 : ∀ i < g.sz, m.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) :=
    fun i hi => (hm.mem g.r b g.sz h.reg i hi).trans (gap_memByte_none hw b i)
  refine ⟨fun r v hr => ?_, ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩, fun r n hr => ?_,
    fun r b' n hr i hi => ?_, fun l r hr => ?_, fun x n hx => ?_, fun x r o hx => ?_, fun a ha => ?_,
    fun w hw' i hi => ?_, rfl, fun r ls hr => ?_, hm.df, hm.roBytes⟩
  · have hr' : S.reg r = some v := hr
    have e : (S.reg r).map (gapS g) = S.reg r := by
      rw [← Gap.st_reg, hst]
    exact (hm.regs r _ (gap_fix e hr')).trans (gapS_eval h v)
  · exact (f1 _ (gap_fix (congrArg SFlags.cf ef) hc)).trans (gapB_eval h c)
  · exact (f2 _ (gap_fix (congrArg SFlags.zf ef) hc)).trans (gapB_eval h c)
  · exact (f3 _ (gap_fix (congrArg SFlags.sf ef) hc)).trans (gapB_eval h c)
  · exact (f4 _ (gap_fix (congrArg SFlags.of ef) hc)).trans (gapB_eval h c)
  · have hr' : (S.regions.set g.r g.lo ++ [g.sz - g.hi])[r]? = some n := hr
    rcases Nat.lt_trichotomy r g.N with hlt' | e | hgt
    · rw [List.getElem?_append_left (by rw [List.length_set]; omega), List.getElem?_set] at hr'
      by_cases e : g.r = r
      · rw [ite_eq_left e, ite_eq_left (show g.r < S.regions.length by omega)] at hr'
        cases hr'
        exact ⟨b, by rw [← e]; exact h.getR⟩
      · rw [ite_eq_right e] at hr'
        obtain ⟨b', hb'⟩ := hm.regions r n hr'
        exact ⟨b', by rw [h.getO (Nat.ne_of_lt hlt') fun x => e x.symm]; exact hb'⟩
    · rw [List.getElem?_append_right (by rw [List.length_set]; omega), List.length_set,
        show r - S.regions.length = 0 by omega, List.getElem?_cons_zero] at hr'
      cases hr'
      exact ⟨b + BitVec.ofNat 64 g.hi, by rw [e]; exact h.getN⟩
    · rw [List.getElem?_eq_none
        (by rw [List.length_append, List.length_set, List.length_singleton]; omega)] at hr'
      cases hr'
  · show m.dmem.get? _ = memByte (g.env env) S.mem r b' i
    rcases h.cases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨-, -, hr'⟩
    · rw [gap_memByte_none hwN, addr_add]
      exact h0 _ (by omega)
    · rw [gap_memByte_none hw]
      exact h0 _ (by omega)
    · rw [← gap_memByte h, emem]
      exact hm.mem r b' n hr' i hi
  · rw [h.baseO (hl _ (gap_mem_of_lookup hr))]
    exact hm.labels l r hr
  · have hx' : (gapS g x, n) ∈ S.bounds := by
      rw [← ebd]
      exact List.mem_map.mpr ⟨(x, n), hx, rfl⟩
    rw [← gapS_eval h]
    exact hm.bounds _ n hx'
  · obtain ⟨o1, -, he⟩ := List.mem_map.mp (gap_mem_of_lookup hx)
    cases he
    show (g.env env).base g.r + BitVec.ofInt 64 (o1 : Int) = _
    rw [h.baseO (Nat.ne_of_lt hlt), h.base, h.baseN, BitVec.add_assoc, ← BitVec.ofInt_natCast,
      ← BitVec.ofInt_add, show (g.hi : Int) + ((o1 : Int) - (g.hi : Int)) = (o1 : Int) by omega]
  · show m.dmem.get? a = env.mem0.get? a
    by_cases hin : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + g.sz
    · have e : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        have := a.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have := h0 (a.toNat - b.toNat) (by omega)
      rw [e] at this
      exact this
    · refine hm.outside a fun r b' n hr hc => ?_
      by_cases e : r = g.r
      · rw [e, h.reg] at hr
        cases hr
        exact hin hc
      · exact ha r b' n (by rw [h.getO (h.neN hr) e]; exact hr) hc
  · have hw2 : g.wr w ∈ S.known := by
      rw [← ekn]
      exact List.mem_map_of_mem hw'
    have t : env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf ((gapS g w.v).eval env) i) := hm.known (g.wr w) hw2 i hi
    rw [gapS_eval h] at t
    rw [h.baseO (hk w hw')]
    exact t
  · have hr' : vlookup r S.vregs = some ls := hr
    rw [hv] at hr'
    cases hr'

/-- **A machine that `S` describes over the cut regions, over the one region.** -/
theorem Match.ofGap {S0 S : SState} {m0 m : MachineData} (hm : Match (g.env env) S m) (h : g.Fits env b)
    (hwf : env.WFRo) (hS : g.ok S = true) (hm0 : Match env S0 m0) : Match env (g.join S0 S) m := by
  obtain ⟨hw, hwN, hl, hk⟩ := Gap.ok_iff hS
  have hlt := h.lt
  have hlo := h.lohi
  have hsz := h.hisz
  have hhi := h.toNat hwf hsz
  obtain ⟨f1, f2, f3, f4⟩ := hm.flags
  have hflag : ∀ {o : Option SBool} {x : Bool}, (∀ c, o = some c → x = c.eval (g.env env)) →
      ∀ c, o.map (gapB g) = some c → x = c.eval env := fun hf c hc => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact (hf u hu).trans (gapB_eval h u).symm
  refine ⟨fun r v hr => ?_, ⟨hflag f1, hflag f2, hflag f3, hflag f4⟩, hm0.regions,
    fun r b' n hr i hi => ?_, fun l r hr => ?_, fun x n hx => ?_, fun x r o hx => ?_, fun a ha => ?_,
    fun w hw' i hi => ?_, hm0.roRegions, fun r ls hr => ?_, hm.df, hm0.roBytes⟩
  · have hr' : (g.st S).reg r = some v := hr
    rw [Gap.st_reg] at hr'
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hr'
    exact (hm.regs r u hu).trans (gapS_eval h u).symm
  · show m.dmem.get? _ = memByte env (S.mem.map g.wr) r b' i
    rw [gap_memByte h]
    by_cases e : r = g.r
    · subst e
      rw [h.reg] at hr
      cases hr
      rw [gap_memByte_none hw]
      by_cases h1 : i < g.lo
      · exact (hm.mem g.r b g.lo h.getR i h1).trans (gap_memByte_none hw b i)
      · by_cases h2 : g.hi ≤ i
        · have t := (hm.mem g.N _ _ h.getN (i - g.hi) (by omega)).trans (gap_memByte_none hwN _ _)
          rw [addr_add, show g.hi + (i - g.hi) = i by omega] at t
          exact t
        · have hti := h.toNat hwf hi
          refine hm.outside _ fun r' b2 n2 hr' hc => ?_
          rw [hti] at hc
          rcases h.cases hr' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hne, hr2⟩
          · omega
          · omega
          · have := hwf.disjointOf g.r r' _ _ _ _ h.free (Ne.symm hne) h.reg hr2
            omega
    · exact hm.mem r b' n (by rw [h.getO (h.neN hr) e]; exact hr) i hi
  · rw [← h.baseO (hl _ (gap_mem_of_lookup hr))]
    exact hm.labels l r hr
  · obtain ⟨⟨u, n'⟩, hu, he⟩ := List.mem_map.mp hx
    cases he
    rw [gapS_eval h]
    exact hm.bounds u n' hu
  · cases hx
  · refine hm.outside a fun r b' n hr hc => ?_
    rcases h.cases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, hr'⟩
    · exact ha g.r b g.sz h.reg (by omega)
    · exact ha g.r _ g.sz h.reg (by omega)
    · exact ha r b' n hr' hc
  · obtain ⟨w', hw2, rfl⟩ := List.mem_map.mp hw'
    show env.mem0.get? (env.base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (byteOf ((gapS g w'.v).eval env) i)
    rw [gapS_eval h, ← h.baseO (hk w' hw2)]
    exact hm.known w' hw2 i hi
  · cases hr

end

/-! ## The walks -/

section
variable [Host] {g : Gap} {env : Env} {b : BitVec 64} {Rd Wr : BitVec 64 → Prop}
variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- A leaf over the cut regions, over the one region. -/
theorem Leaf.Holds.ofGap {S0 : SState} {m0 : MachineData} {lf : Leaf} {st : MachineState}
    (hh : lf.Holds (g.env env) k st) (h : g.Fits env b) (hwf : env.WFRo) (hS : g.ok lf.S = true)
    (hm0 : Match env S0 m0) : (g.leaf S0 lf).Holds env k st := by
  obtain ⟨hm, hc, hs⟩ := hh
  refine ⟨hm.ofGap h hwf hS hm0, gap_conds h hc, ?_⟩
  show (g.stop lf.stop).Ok env k st
  cases hst : lf.stop with
  | callAt t i => rw [hst] at hs; simpa only [Gap.stop, Stop.Ok, gapS_eval h] using hs
  | jmpAt t => rw [hst] at hs; simpa only [Gap.stop, Stop.Ok, gapS_eval h] using hs
  | ret a => rw [hst] at hs; simpa only [Gap.stop, Stop.Ok, gapS_eval h] using hs
  | _ => rw [hst] at hs; exact hs

/-- **A walk's leaves, reached with no access of the gap**: `run_reachesAcc` for the leaves of `runGap`. -/
theorem run_reachesGap (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : runGap g code jt cuts i S fuel = some lv) (h : g.Fits env b) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m) (hin : g.In Rd Wr env) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  unfold runGap at hw
  split at hw
  case isFalse => cases hw
  case isTrue hS =>
  obtain ⟨lv', hr, hw⟩ := Option.bind_eq_some_iff.mp hw
  split at hw
  case isFalse => cases hw
  case isTrue hL =>
  cases hw
  rw [List.all_eq_true] at hL
  have hsz := h.hisz
  have hlo := h.lohi
  refine (run_reachesAcc (env := g.env env) hp hr (h.wf hwf) (fun lf hlf => ?_) (hm.toGap h hS)
    (fun r b' n hb i hi => ?_) (fun r b' n hb hro i hi => ?_)).monoR fun st ⟨lf, hlf, hh⟩ =>
      ⟨_, List.mem_map_of_mem hlf, hh.ofGap h hwf (hL lf hlf) hm⟩
  · have := hret _ (List.mem_map_of_mem hlf)
    revert this
    show (g.stop lf.stop).RetOk env k → lf.stop.RetOk (g.env env) k
    cases lf.stop <;> exact fun x => x
  · rcases h.cases hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hne, hb'⟩
    · rw [addr_add]
      exact (hin g.r b g.sz h.reg _ (by omega)).1 fun _ => .inr (Nat.le_add_right _ _)
    · exact (hin g.r _ g.sz h.reg i (by omega)).1 fun _ => .inl hi
    · exact (hin r b' n hb' i hi).1 fun e => absurd e hne
  · have hro' : r ∉ g.ro := hro
    have hrr : r ≠ g.r := fun e => hro' (by rw [e]; exact h.rIn)
    have hrN : r ≠ g.N := fun e => hro' (by rw [e]; exact h.nIn)
    rw [h.getO hrN hrr] at hb
    exact (hin r b' n hb i hi).2 hro'

/-- `walk_thenRo` with no access of the gap (`run_reachesGap`). -/
theorem walk_thenGap {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : runGap g code jt cuts i S = some lv) (h : g.Fits env b) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) (hin : g.In Rd Wr env)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually tr R st') lv) :
    Eventually tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (run_reachesGap hp hw h hwf (fun _ x => mem_of_allOf hret x) hm hin)
    fun st ⟨lf, hlf, hh⟩ => mem_of_allOf cont hlf st hh

/-- `Cfg.At2.walkRo` with no access of the gap (`run_reachesGap`). -/
theorem Cfg.At2.walkGap {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cfg.Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {gh : Nat → BitVec 64} {st : MachineState}
    (hp : Placed code k) {rel : Option (BitVec 64 → Prop)} (hA : Cfg.At2 k m0 fsz Out H A P gh st rel)
    (h : g.Fits (A.envAt k gh st.data) b) (hin : g.In Rd Wr (A.envAt k gh st.data)) {lv : List Leaf}
    (hw : runGap g code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k gh st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k gh st.data) k st' → Eventually tr R st') lv) :
    Eventually tr R st :=
  walk_thenGap hlift hp hw h hA.wf hret hin hA.pc hA.m cont

/-- `panic_walkRo` with no access of the gap (`run_reachesGap`). -/
theorem panic_walkGap {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) (hwf : env.WFRo) {S : SState}
    (hS : stFree none S = true) (h : g.Fits env b) {j r : Nat} {cs : List (SBool × Bool)} {S' : SState}
    {l : Label} (hw : runGap g code jt cuts j S = some [⟨cs, S', .call l r⟩]) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data) (hin : g.In Rd Wr env) :
    Eventually tr (fun s => s.pc = Kraken.Labels.label! l) st :=
  walk_thenGap (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hlift hp hw
    ⟨h.reg, h.len, h.lohi, h.hisz, h.free, h.sub, h.rIn, h.nIn⟩ ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
    ⟨rfl, trivial⟩ hin hpc (Match.ret hm hS) ⟨fun _ ⟨_, _, hpc'⟩ => .done _ hpc'.1, trivial⟩

end

end

#guard_axioms run_reachesGap
#guard_axioms panic_walkGap

end NativeRustcX64.Sym
