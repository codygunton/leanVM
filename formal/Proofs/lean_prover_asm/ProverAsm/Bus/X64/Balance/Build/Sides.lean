module

public import ProverAsm.Bus.X64.Balance.Build.Copy
public import ProverAsm.Bus.X64.Balance.Build.LeafVals
public import ProverAsm.Bus.X64.Balance.ShapeKit

/-!
# `prove_balance`'s sides' loop: the heads and the blocks' sizes (889 to 1065)

Each side `s` (`c915 s`) first sums its blocks' sizes `2^κ` (the loops 955, 1026, 1052: 16, 4 and 1 blocks at a
time), reading each block's `kappa` through region 7, a range of the side's blocks, an entry region; then its blocks
(`c1065 s`). Every cut carries `SQ`: part A's facts (`PA`) and the blocks' `Vec` (`VecI`: its length at most its
capacity, its buffer of `88` bytes an entry a block of `L` unless the capacity is `0`). A side with no blocks goes on
to the next side's head; after the last side, the levels' cut `c1195` with `QL (blkM lbs) none`, the push side's three
framework blocks having made the `Vec` nonempty.

- `VG`: the `Vec` holds the `LeafBlock`s of `V`; `blkM`: what the levels keep of its buffer, for part B;
- `e889`: the `Vec` empty at side 0's head;
- `edge_in7`: an edge whose one new region (7) is a range of a side's blocks.

The heads' and the loops' steps are in `Build/Sizes.lean`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq and_self)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open LeanVM.Parameters (E)
open ProverAsm.Transcript.X64Tier (LimbsAt)
open ProverAsm.Contract.Bus.Callees (LeafBlockAt)

@[expose] public section

/-- **The blocks' `Vec`** (capacity ghost 1081, buffer 1082, length 1002): the length at most the capacity, the
buffer's `88 cap` bytes below `2^63` and, unless the capacity is `0`, a block of `L` older than none of part A's
(`PA` on the blocks after it), so that `grow_one` may free it. -/
def VecI (a : BalanceArgs) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  (g 1002).toNat ≤ (g 1081).toNat ∧ 88 * (g 1081).toNat < 2 ^ 63 ∧
    ((g 1081).toNat = 0 ∨ ∃ L1 L2, L = L1 ++ (g 1082, 88 * (g 1081).toNat) :: L2 ∧ PA a L2 g)

/-- **The `Vec`'s contents are `V`**: its buffer and length `V`'s, `V`'s terms' blocks blocks of `L` other than the
buffer. -/
def VG (V : BlkV) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  g 1082 = V.p ∧ (g 1002).toNat = V.lbs.length ∧ ∀ x ∈ V.X, x ∈ L ∧ x ≠ (g 1082, 88 * (g 1081).toNat)

/-- **What every cut of the sides' loop carries**: `PA`, the blocks' `Vec`, `8(%rsp)` its buffer, its contents `V`. -/
def SQ (a : BalanceArgs) (V : BlkV) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  PA a L g ∧ VecI a L g ∧ g 1001 = g 1082 ∧ VG V L g

/-- Side `s`'s blocks' count. -/
abbrev len (a : BalanceArgs) (s : Nat) : Nat := (sideBs a s).length

/-- **At side `s`'s head** (915): `SQ`; `664(%rsp)` the `Vec`'s length; past side 0 the `Vec` nonempty; R9 (ghost
32) `r9max`. -/
def Q915 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a V L g ∧ g 1083 = g 1002 ∧ (s = 0 ∨ 1 ≤ (g 1002).toNat) ∧ g 32 = BitVec.ofNat 64 r9max

/-- The facts of side `s`'s sizes' loops: `SQ`; RAX (31) the side's count `n`, RBX (32) its slice, R12 (`r12`) the
weights' count, `104(%rsp)` (1013) the weights, R9 (`r9`) `r9max`. -/
def LQ (a : BalanceArgs) (V : BlkV) (s : Nat) (r9 r12 : Nat) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) : Prop :=
  SQ a V L g ∧ (g 31).toNat = len a s ∧ g 32 = g (ptrG s) ∧ g r9 = BitVec.ofNat 64 r9max ∧ g r12 = g (1240 + 8 * s) ∧
    g 1013 = g (1239 + 8 * s)

/-- `x mod 16`, or `16` for a multiple of `16`. -/
def m16 (n : Nat) : Nat := if n % 16 = 0 then 16 else n % 16

/-- `x mod 4`, or `4` for a multiple of `4`. -/
def m4 (n : Nat) : Nat := if n % 4 = 0 then 4 else n % 4

/-- **The 16-wide loop's head** (955): RDX (34) `m16 n`, RCX (33) `n - m16 n`, R8 (35) the blocks left `r8`, past
`m16 n` by a multiple of 16; region 7 (1410) from block `n - r8`'s `kappa`, RSI (1420) 600 past it. -/
def Q955 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => LQ a V s 36 38 L g ∧ (g 34).toNat = m16 (len a s) ∧ (g 33).toNat = len a s - m16 (len a s) ∧
    m16 (len a s) < (g 35).toNat ∧ (g 35).toNat ≤ len a s ∧ ((g 35).toNat - m16 (len a s)) % 16 = 0 ∧
    g 1410 = g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - (g 35).toNat)) ∧ g 1420 = g 1410 + BitVec.ofNat 64 600

/-- **The 4-wide loop's head** (1026): RCX (33) `n - m4 n`, `k` blocks left before it (`-RDX`, 34), a multiple of
4; region 7 (1410) from block `n - m4 n - k`'s `kappa`, RSI (1420) 120 past it. -/
def Q1026 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => LQ a V s 35 37 L g ∧ (g 33).toNat = len a s - m4 (len a s) ∧ ∃ k, 4 ≤ k ∧ k % 4 = 0 ∧
    k ≤ len a s - m4 (len a s) ∧ g 34 = 0 - BitVec.ofNat 64 k ∧
    g 1410 = g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - m4 (len a s) - k)) ∧ g 1420 = g 1410 + BitVec.ofNat 64 120

/-- **The scalar loop's head** (1052): RDX (33) the blocks left, at least one; region 7 (1410) block `n - RDX`'s
`kappa`. -/
def Q1052 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => LQ a V s 35 37 L g ∧ 1 ≤ (g 33).toNat ∧ (g 33).toNat ≤ len a s ∧
    g 1410 = g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - (g 33).toNat))

/-- **The blocks' loop's head** (1065) at block `b` (RBP, 31) of side `s`: `SQ`; R9 (32) `r9max`, R12 (34) the
weights' count, `104(%rsp)` the weights; region 8 (1412) the block, region 7 (1411) its offset in layout `s`'s
offsets; `232(%rsp)` (1029) past the side's blocks; the `LeafBlock`s so far those before
block `b`. -/
def Q1065 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a V L g ∧ g 32 = BitVec.ofNat 64 r9max ∧ g 34 = g (1240 + 8 * s) ∧ g 1013 = g (1239 + 8 * s) ∧
    (g 31).toNat < len a s ∧ g 1412 = g (ptrG s) + BitVec.ofNat 64 (40 * (g 31).toNat) ∧
    g 1411 = g (1163 + 4 * s) + BitVec.ofNat 64 (8 * (g 31).toNat) ∧
    g 1029 = g (ptrG s) + BitVec.ofNat 64 (40 * len a s) ∧ V.lbs = lbsUp a s (g 31).toNat

/-- **The bounds on the leaf blocks** that part B reads: at most `201`, each `kappa` below 64, at most `2 ^ 40` terms
each. -/
def LbsOk (lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock) : Prop :=
  lbs.length ≤ 201 ∧ ∀ b ∈ lbs, b.kappa < 64 ∧ b.terms.size ≤ 2 ^ 40

/-- **What the levels keep of the blocks' buffer**: it holds the model's blocks `lbs`, with their bounds. -/
def blkM (lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock) (L : List (BitVec 64 × Nat)) (d : DataMem)
    (p : BitVec 64) (ks : List (Nat × Nat)) : Prop :=
  LBsOf L d p ks lbs ∧ (∀ x ∈ ks, x.1 < 64) ∧ ks.length ≤ 201

theorem off_add_off (p : BitVec 64) (i j : Nat) : off (off p i) j = off p (i + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The blocks' `(kappa, rows)` from their `LeafBlock`s. -/
theorem LBsOf.kr {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBsOf L d p ks lbs) : KRAt d p ks := by
  obtain ⟨-, hnw, hks, -, tps, hb⟩ := h
  refine ⟨hnw, fun j hj => ?_⟩
  subst hks
  rw [List.length_map] at hj
  obtain ⟨-, -, -, h3, h4, -⟩ := (hb j hj).1
  rw [off_add_off] at h3 h4
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]
  exact ⟨h3, h4⟩

theorem blkM_inv (lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock) : BufInv (blkM lbs) where
  keep hk h := ⟨h.1.keep hk, h.2⟩
  mono hL h := ⟨h.1.mono hL, h.2⟩
  kr h := h.1.kr

/-- **The blocks' buffer at the levels** from `V`'s contents. -/
theorem blkM_of {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : DataMem}
    (hok : LbsOk V.lbs) (hW : WL a V L g) (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hV : LV V d) (hne : V.lbs ≠ []) :
    blkM V.lbs L d V.p (V.lbs.map fun b => (b.kappa, b.rows)) := by
  have hp := hW.2.2.1.resolve_left hne
  refine ⟨⟨by rw [List.length_map]; exact hp, by rw [List.length_map]; exact hp.nowrap hnw, rfl,
    fun b hb => (hok.2 b hb).2, ?_⟩, fun x hx => ?_, by rw [List.length_map]; exact hok.1⟩
  · have hc : ∀ j, ∃ tp, ∀ h : j < V.lbs.length, LeafBlockAt d (off V.p (88 * j)) tp V.lbs[j] ∧
        (0 < V.lbs[j].terms.size → InL V.X tp (48 * V.lbs[j].terms.size)) ∧ NoWrap tp (48 * V.lbs[j].terms.size) :=
      fun j => by
        by_cases h : j < V.lbs.length
        · obtain ⟨tp, ht⟩ := hV j h
          exact ⟨tp, fun _ => ht⟩
        · exact ⟨0, fun h' => absurd h' h⟩
    choose tps ht using hc
    exact ⟨tps, fun j hj => ⟨(ht j hj).1, fun h0 => ((ht j hj).2.1 h0).mono hW.2.2.2, (ht j hj).2.2⟩⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact (hok.2 b hb).1

/-- **Part B's facts at the scan's head** from the levels'. -/
theorem Q1584A.blk {lbs : List ProverAsm.Model.Bus.Leaves.LeafBlock} {σ : RtState} {L : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (h : Q1584A (blkM lbs) σ L g d) : Q1584 lbs 0 σ L g d := by
  obtain ⟨p, ks, hs, h32, h33, h31, h82, h83, hM, h64, h201⟩ := h
  exact ⟨p, ks, hs, h32, h33, h31, h82, h83, hM, h64, h201⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {V : BlkV}

/-! ## Ghosts, values -/

omit [Host] in
theorem keepA_sub : ∀ j ∈ keepA, j ∈ keepS := fun _ hj => List.mem_append_left _ hj

omit [Host] in
/-- `SQ` under ghosts that agree on `keepS` and below 31. -/
theorem SQ.keep {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} (h : SQ a V L g)
    (hk : ∀ j ∈ keepS, g' j = g j) (hlo : ∀ j < 31, g' j = g j) : SQ a V L g' := by
  obtain ⟨hPA, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  have e : ∀ j ∈ [1001, 1002, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  refine ⟨hPA.keep (fun x hx => hx) (fun j hj => hk j (keepA_sub j hj)) hlo, ?_, ?_, ?_⟩
  · unfold VecI
    rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]
    refine ⟨h1, h2, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, ?_⟩⟩
    exact hP.keep (fun x hx => hx) (fun j hj => hk j (keepA_sub j hj)) hlo
  · rw [e 1001 (by simp), e 1082 (by simp)]
    exact h4
  · unfold VG
    rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]
    exact h5

omit [Host] in
/-- `SQ` with more, newer blocks. -/
theorem SQ.app {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h : SQ a V L g)
    (Lx : List (BitVec 64 × Nat)) : SQ a V (Lx ++ L) g := by
  obtain ⟨hPA, ⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨hPA.keep (fun x hx => List.mem_append_right _ hx) (fun _ _ => rfl) (fun _ _ => rfl), ⟨h1, h2, ?_⟩, h4, h5,
    h6, fun x hx => ⟨List.mem_append_right _ (h7 x hx).1, (h7 x hx).2⟩⟩
  exact h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨Lx ++ L1, L2, by rw [hL, List.append_assoc], hP⟩

omit [Host] in
/-- The blocks' buffer is a block of `L` unless its capacity is `0`. -/
theorem VecI.mem {a : BalanceArgs} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h : VecI a L g) :
    (g 1081).toNat = 0 ∨ (g 1082, 88 * (g 1081).toNat) ∈ L :=
  h.2.2.imp_right fun ⟨L1, L2, hL, _⟩ => by rw [hL]; exact List.mem_append_right _ List.mem_cons_self

omit [Host] in
theorem keepSV_mem : ∀ j ∈ keepS, (j, Sym.var j) ∈ keepSV := fun _ hj => List.mem_map_of_mem hj

/-- The ghosts a leaf's `hasG` check gives. -/
theorem gS {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true) (env : Env) {j : Nat}
    {v : Sym} (hj : (j, v) ∈ vs) : gOf (sigmaOf A B lf.S) env j = v.eval env :=
  gOf_key hg env hj

/-- `keepS`'s ghosts after an edge whose `hasG` check keeps them. -/
theorem gS_keep {A B : Cut2} {pre : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] (pre ++ keepSV) lf = true)
    (env : Env) : ∀ j ∈ keepS, gOf (sigmaOf A B lf.S) env j = env.vars j :=
  fun j hj => gS hg env (List.mem_append_right _ (keepSV_mem j hj))

/-- `WV`'s ghosts after an edge whose `hasG` check keeps `keepA`'s. -/
theorem wv_keep {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true)
    (hvs : ∀ j ∈ keepA, (j, Sym.var j) ∈ vs) {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    ∀ j ∈ wvG, gOf (sigmaOf A B lf.S) (A.envAt k g d) j = g j :=
  fun j hj => gS hg _ (hvs j (keepA_wv j hj))

omit [Host] in
/-- **The blocks of `L` hold what `WV` reads** at a cut that carries the `Vec`'s facts. -/
theorem vec_wl {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (hP : PA a L g)
    (hV : VecI a L g) (hG : VG V L g) : WL a V L g := by
  refine ⟨hP.wl.1, hP.wl.2.1, ?_, fun x hx => (hG.2.2 x hx).1⟩
  rcases hV.mem with h0 | hx
  · exact .inl (List.eq_nil_of_length_eq_zero (by have := hV.1; have := hG.2.1; omega))
  · refine .inr ⟨_, hx, by rw [hG.1], ?_⟩
    have := hV.1
    rw [← hG.1, ← hG.2.1]
    dsimp only
    omega

omit [Host] in
theorem SQ.wts {a : BalanceArgs} {V : BlkV} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h : SQ a V L g) :
    WL a V L g := vec_wl h.1 h.2.1 h.2.2.2

omit [Host] in
theorem sq_wts {a : BalanceArgs} {V : BlkV} {s : Nat} : ∀ σ L g d, Q915 a V s σ L g d → WL a V L g :=
  fun _ _ _ _ hq => hq.1.wts

/-- **The side's `β` in ghosts 1142 to 1144** after an edge whose `hasG` check keeps them. -/
theorem beta_keep {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true)
    (h2 : (1142, Sym.var 1142) ∈ vs) (h3 : (1143, Sym.var 1143) ∈ vs) (h4 : (1144, Sym.var 1144) ∈ vs) {x : E}
    {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (hβ : LimbsAt x g 1142) :
    LimbsAt x (gOf (sigmaOf A B lf.S) (A.envAt k g d)) 1142 :=
  LimbsAt.of3 hβ (gS hg _ h2) (gS hg _ h3) (gS hg _ h4)

/-- **Side `s`'s `β` copied to ghosts 1142 to 1144** at its head, from its words `1241 + 8 s` to `1243 + 8 s`. -/
theorem beta_in {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true) {s : Nat}
    (h2 : (1142, Sym.var (1241 + 8 * s)) ∈ vs) (h3 : (1143, Sym.var (1242 + 8 * s)) ∈ vs)
    (h4 : (1144, Sym.var (1243 + 8 * s)) ∈ vs) {x : E} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hβ : LimbsAt x g (1241 + 8 * s)) : LimbsAt x (gOf (sigmaOf A B lf.S) (A.envAt k g d)) 1142 :=
  LimbsAt.of3 hβ (gS hg _ h2) (by rw [show 1241 + 8 * s + 1 = 1242 + 8 * s by omega]; exact gS hg _ h3)
    (by rw [show 1241 + 8 * s + 2 = 1243 + 8 * s by omega]; exact gS hg _ h4)

/-- A leaf's tested condition. -/
theorem cond_of {env : Env} {lf : Leaf} (hc : CondsOk env lf.conds) {c : SBool} {b : Bool}
    (h : condIn c b lf = true) : c.eval env = b :=
  mem_of_allOf hc (List.contains_iff_mem.mp h)

/-! ## Arithmetic -/

omit [Host] in
theorem andW32_toNat (v : BitVec 64) (hx : v.toNat < 2 ^ 32) (k : Nat) (hk : k < 32) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 v) (BitVec.ofNat 64 (2 ^ k - 1))).toNat = v.toNat % 2 ^ k := by
  have hk2 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt v.toNat (Nat.two_pow_pos k)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `x mod 2^k`, or `2^k` for a multiple of it, at 32 bits (`and`, `cmove`), of a value below `2^32`. -/
theorem remW_eval (env : Env) (x : Sym) (hx : (x.eval env).toNat < 2 ^ 32) (k : Nat) (hk : k < 32) :
    ((Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit (2 ^ k - 1))) (.lit 0)) (.lit (2 ^ k))
      (.bin .and .W32 (.un .trunc .W32 x) (.lit (2 ^ k - 1)))).eval env).toNat =
      if (x.eval env).toNat % 2 ^ k = 0 then 2 ^ k else (x.eval env).toNat % 2 ^ k := by
  have hy := andW32_toNat (x.eval env) hx k hk
  have hlt : (x.eval env).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hk2 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have hc : CmpOp.apply .eq .W32
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (x.eval env)) (BitVec.ofNat 64 (2 ^ k - 1)))
      (BitVec.ofNat 64 0) = decide ((x.eval env).toNat % 2 ^ k = 0) := by
    simp only [CmpOp.apply, low, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, hy, BitVec.toNat_ofNat]
    omega
  simp only [Sym.eval, SBool.eval, hc]
  by_cases h0 : (x.eval env).toNat % 2 ^ k = 0
  · simp only [h0, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hy

theorem rem16_eval (env : Env) (x : Sym) (hx : (x.eval env).toNat < 2 ^ 32) :
    ((rem16 x).eval env).toNat = m16 (x.eval env).toNat :=
  remW_eval env x hx 4 (by decide)

theorem rem4_eval (env : Env) (x : Sym) (hx : (x.eval env).toNat < 2 ^ 32) :
    ((rem4 x).eval env).toNat = m4 (x.eval env).toNat :=
  remW_eval env x hx 2 (by decide)

omit [Host] in
theorem add_sub_lit (x : BitVec 64) {a b : Nat} (hab : b ≤ a) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem lit_add_sub (x : BitVec 64) {a b : Nat} (hab : b ≤ a) :
    BitVec.ofNat 64 a + x - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  rw [BitVec.add_comm]
  exact add_sub_lit x hab

omit [Host] in
theorem add_lit_add (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Host] in
theorem sub_toNat (x y : BitVec 64) (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)

/-- `b + 40 i` as the code computes it. -/
theorem at40_eval (env : Env) (b i : Sym) :
    (at40 b i).eval env = b.eval env + BitVec.ofNat 64 (40 * (i.eval env).toNat) := by
  simp only [at40, Sym.eval, add_eq, mul_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize (i.eval env).toNat = n
  omega

/-- A side's count is below `2^32`: at most 64 tables' blocks and the framework's three. -/
theorem len_lt (h : BalanceInputs rt S σ0 a m0) (s : Nat) : len a s < 2 ^ 32 := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := h.bounded
  unfold len sideBs maxSideBlocks at *
  rcases s with _ | _ | s <;>
    simp [sidesOf, ProverAsm.Model.Bus.Balance.frameworkPush, ProverAsm.Model.Bus.Balance.frameworkPull] <;> omega

omit [Host] in
/-- The push side has the framework's three blocks. -/
theorem len0 (a : BalanceArgs) : 3 ≤ len a 0 := by
  simp [len, sideBs, sidesOf, ProverAsm.Model.Bus.Balance.frameworkPush]

/-- **A side's ghosts** from `PA`: its slice the entry's, its count its blocks'. -/
theorem side_at (h : BalanceInputs rt S σ0 a m0) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    (hargs : ArgsG g m0) {L : List (BitVec 64 × Nat)} (hPA : PA a L g) {s : Nat} (hs : s < 3) :
    g (ptrG s) = sideP m0 s ∧ (g (cntG s)).toNat = len a s := by
  obtain ⟨h1, h2, -, -⟩ := hPA.2 s hs
  obtain ⟨e1, e2⟩ := side_ghosts h hA hargs hs
  exact ⟨h1.trans e1, by rw [cntG, h2]; exact e2⟩

/-- **A range of a side's blocks**: not wrapping, its bytes inputs. -/
theorem side_range (h : BalanceInputs rt S σ0 a m0) {s : Nat} (hs : s < 3) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ 40 * len a s) :
    NoWrap (sideP m0 s + BitVec.ofNat 64 o) n ∧
      ∀ i < n, a.inputs (sideP m0 s + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hnw := side_nw h hs
  unfold NoWrap at hnw ⊢
  unfold len at hon
  refine ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_⟩
  rw [add_lit_add]
  exact side_inputs h hs (by omega)

/-- **An input range is apart from a cut's region below 7 that is not read-only** (the frame or the result). -/
theorem in_low (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {extA ext : List (Nat × Nat)}
    (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ ext) (hlow : ∀ j < 31, g' j = g j)
    (hro : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ B.ro) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hin : ∀ i < n, a.inputs (b + BitVec.ofNat 64 i)) {r2 : Nat} {b2 : BitVec 64} {n2 : Nat} (h27 : r2 < 7)
    (hb2 : (B.regions g')[r2]? = some (b2, n2)) (hro2 : r2 ∉ B.ro) : Apart b n b2 n2 := by
  obtain ⟨hapF, hapR⟩ := inputs_apart h hS hn hnw hin
  rcases c0_reg h hA hrsA hlabA h27 (b := b2) (n := n2) (by
      rw [Cut.regions_get, hrsA, List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← rsF_regions hlow h27,
        ← List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← hrs, ← Cut.regions_get]; exact hb2)
    with ⟨rfl, rfl, rfl⟩ | ⟨h0, -⟩
  · exact hapF
  · obtain rfl | hr2' : r2 = 1 ∨ 2 ≤ r2 := by omega
    · have hb1 : b2 = reg m0 .rdi ∧ n2 = 120 := by
        rw [Cut.regions_get, hrs, rsF_eq] at hb2
        simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2
        exact ⟨hb2.1 ▸ (hlow 5 (by decide)).symm ▸ (hA.fixed.regs .rdi).symm ▸ rfl, hb2.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hb1
      exact hapR
    · exact absurd (hro r2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hro2

/-- The bounds `alignL` at a cut whose region 0 is the frame. -/
theorem alignL_ok (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)) :
    ∀ q ∈ alignL, (q.1.eval env).toNat < q.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact alignF_ok h hS h0 q hq
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0 (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **An edge to a cut whose one new region (7) is a range of side `s`'s blocks**, an entry region, read-only. -/
theorem edge_in7 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {j n : Nat}
    (hrs : B.rs = rsF ++ [(j, n)]) (hn : 0 < n) (hbd : B.bounds = alignL) (hro : ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ B.ro)
    (hborn : B.born = []) {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B 7 σo wo) lf = true) (hlimA : missesR XA lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') {s : Nat} (hs : s < 3)
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      (∃ o, o + n ≤ 40 * len a s ∧ gOf (sigmaOf A B lf.S) (A.envAt k g st.data) j = sideP m0 s + BitVec.ofNat 64 o) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [7] B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hlow : ∀ i < 31, gOf (sigmaOf A B lf.S) (A.envAt k g st.data) i = g i :=
    fun i hi => gOf_low (leafOk_edge_low hok).2 _ hi
  set g' := gOf (sigmaOf A B lf.S) (A.envAt k g st.data)
  have h7 : (B.regions g')[7]? = some (g' j, n) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, (B.regions g')[r]? = some (b, m) → r < 8 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hb
      cases hb
  have h0B : (B.envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  refine edge_stepE (XB := [7]) h hS hA hrsA hlabA hrs (by rw [hrs, rsF_eq]; simp [hn])
    (by rw [hrs, rsF_eq]; rfl) (by rw [hbd]; rfl) hok hlimA hl fun σ L hs' hreg hq => ?_
  obtain ⟨⟨o, ho, hj⟩, hal, hq'⟩ := hB σ L hs' hreg hq
  obtain ⟨hnw, hin⟩ := side_range h hs hn ho
  rw [← hj] at hnw hin
  refine ⟨fun r b m h7r hb => ?_, fun r hr => ?_, fun r r2 b m b2 m2 h7r hne hx hb hb2 hro2 => ?_, hal,
    fun q hq => alignL_ok h hS h0B q (List.mem_append_right _ hq), hq'⟩
  · obtain rfl : r = 7 := by have := hlen hb; omega
    rw [h7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl ⟨List.mem_singleton_self _, fun i hi => by
      obtain ⟨h1, h2, h3⟩ := input_byte h (hin i hi)
      exact ⟨h1, h2, h3⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨le_refl _, by rw [hborn]; exact List.not_mem_nil, fun b m hb => ?_⟩
    rw [h7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨fun i hi => hs'.2.1.getRt (input_byte h (hin i hi)).2.1 (input_byte h (hin i hi)).1, hnw,
      fun i hi => input_not_out h (hin i hi)⟩
  · obtain rfl : r = 7 := by have := hlen hb; omega
    rw [h7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hro2' : r2 ∉ B.ro := hro2.resolve_left (fun hc => hc (hro 7 (by simp)))
    have h27 : r2 < 7 := by have := hlen hb2; omega
    exact in_low h hS hA hrsA hlabA hrs hlow (fun r hr => hro r (by simp at hr ⊢; omega)) hn hnw hin h27 hb2 hro2'

/-! ## Side 0's head -/

/-- **To side 0's head** (889 to 915): the blocks' `Vec` empty. -/
theorem e889 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c889 (BaseE rt S σ0 m0 a [7, 8] c889 (WQ a .nil (QPA a))) g st
      (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk c889 (.edge (c915 0) 7 σo wo) lf = true)
    (hchk : (missesR [7, 8] lf && hasG c889 (c915 0) [] w889vs lf && frameOnly lf) = true)
    {st' : MachineState} (hl : lf.Holds (c889.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 0) (BaseE rt S σ0 m0 a [] (c915 0) (WQ a .nil (Q915 a .nil 0)))
      (gOf (sigmaOf c889 (c915 0) lf.S) (c889.envAt k g st.data)) st' (rtRel σ0.own) := by
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hmiss, hg⟩, hfo⟩ := hchk
  have hlow : ∀ i < 31, gOf (sigmaOf c889 (c915 0) lf.S) (c889.envAt k g st.data) i = g i :=
    fun i hi => gOf_low (leafOk_edge_low hok).2 _ hi
  refine edge_plain h hS hA rfl rfl rfl rfl rfl hok hmiss hl fun σ L hs' hreg hq => ?_
  obtain ⟨hq, hwv⟩ := hq
  have hv : ∀ j v, (j, v) ∈ w889vs → gOf (sigmaOf c889 (c915 0) lf.S) (c889.envAt k g st.data) j =
      v.eval (c889.envAt k g st.data) := fun j v hj => gS hg _ hj
  have hk : ∀ j ∈ keepA, gOf (sigmaOf c889 (c915 0) lf.S) (c889.envAt k g st.data) j = g j :=
    fun j hj => hv j (.var j) (List.mem_append_right _ (keepV_mem j hj))
  have h1002 := hv 1002 (.lit 0) (by simp [w889vs])
  have h1081 := hv 1081 (.lit 0) (by simp [w889vs])
  refine ⟨⟨⟨hq.keep (fun x hx => hx) hk hlow, ⟨?_, ?_, .inl ?_⟩, ?_, hv 1082 (.lit 8) (by simp [w889vs]), ?_,
    fun _ hx => absurd hx List.not_mem_nil⟩, ?_, .inl rfl,
    hv 32 (.lit r9max) (by simp [w889vs])⟩, WV.edge h hS hA hreg hs'.2.2.1 hok hmiss hl hfo (PA.wl hq)
      (fun j hj => hk _ (keepA_wv _ hj)) hwv⟩
  · rw [h1002, h1081]
  · rw [h1081]; show 88 * (BitVec.ofNat 64 0).toNat < 2 ^ 63; decide
  · rw [h1081]; rfl
  · rw [hv 1001 (.lit 8) (by simp [w889vs]), hv 1082 (.lit 8) (by simp [w889vs])]
  · rw [h1002]; rfl
  · rw [hv 1083 (.lit 0) (by simp [w889vs]), h1002]

/-! ## A side's head -/

omit [Host] in
theorem ptrG_keep : ∀ s < 3, ptrG s ∈ keepS ∧ cntG s ∈ keepS ∧ 1239 + 8 * s ∈ keepS ∧ 1240 + 8 * s ∈ keepS := by
  intro s hs
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

/-- `x == 0` tested. -/
theorem isZ_eval (env : Env) (x : Sym) (b : Bool) (h : (isZ x).eval env = b) : (x.eval env == 0) = b := by
  simpa [isZ, SBool.eval, Sym.eval, cmp_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self] using h

/-- `x < c` tested, negated. -/
theorem nult_eval (env : Env) (x : Sym) (c : Nat) (b : Bool) (h : (SBool.not (.cmp .ult .W64 x (.lit c))).eval env =
    b) :
    decide ((x.eval env).toNat < (BitVec.ofNat 64 c).toNat) = !b := by
  simp only [SBool.eval, Sym.eval, cmp_ult] at h
  rw [← h, Bool.not_not]

end

end

end ProverAsm.Bus.X64.Balance.Steps
