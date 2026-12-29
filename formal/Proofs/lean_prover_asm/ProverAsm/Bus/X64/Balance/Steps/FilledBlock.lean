module

public import ProverAsm.Bus.X64.Balance.Steps.FilledPush

/-!
# `prove_balance`'s groups: the delta pushed onto `filled`

With fewer terms than `group[j + 1]` (2169), window `j`'s delta is `filled`'s next block (`nextOf`): its fields are
`group[j + 1]`'s, its constant the two constants' sum (their limbs XORed, `limbW_add`). With room in `filled` (1971)
the code writes it into `filled`'s slot `j + 1` (1974 to 1985).

- `e2169_1971`: the delta's fields read (`DeltaF`), `filled` not full (`Q1971`).
- `e1971_1974`, `e1974_1985`: the delta written into `filled`'s slot `j + 1` (`block_at`, `FilledIn.push`).
- `e2169_2185`, `e2185_2186`, `e2186_1971`: `filled` full, `grow_one(&filled)` through `grown_stepB` (its
  capacity and buffer at `2088(%rsp)`, ghosts 1260 and 1261), its blocks moved (`FilledIn.moved`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec leafBlockGrowOneLabel)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Statement.TranscriptTier (VecHdr)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- **A block's fields in the ghosts**: its side, offset, kappa and rows (1008 to 1011), its constant's limbs (1002,
1003 and `c2`). -/
def DeltaF (g : Nat → BitVec 64) (c2 : Nat) (b : LeafBlock) : Prop :=
  (g 1008).toNat = b.side ∧ (g 1009).toNat = b.offset ∧ (g 1010).toNat = b.kappa ∧
    (g 1011).toNat = b.rows ∧ g 1002 = BitVec.ofNat 64 (limbW b.constPart 0) ∧
    g 1003 = BitVec.ofNat 64 (limbW b.constPart 1) ∧ g c2 = BitVec.ofNat 64 (limbW b.constPart 2)

/-- Blocks apart pairwise: a block of the middle part apart from those of the others. -/
theorem apart_mid {A B C : List (BitVec 64 × Nat)} (h : (A ++ B ++ C).Pairwise fun x y => Apart x.1 x.2 y.1 y.2) :
    ∀ x ∈ B, ∀ y ∈ A ++ C, Apart x.1 x.2 y.1 y.2 := by
  intro x hx y hy
  rw [List.pairwise_append, List.pairwise_append] at h
  rcases List.mem_append.mp hy with hy | hy
  · exact Apart.symm' (h.1.2.2 y hy x hx)
  · exact h.2.2 x (List.mem_append_right _ hx) y hy

/-- **Window `j`'s delta to push**: window `j`'s context (`WinC`, `filled`'s blocks `Lf1 ++ Lf2`); the delta
`filled`'s next block (`nextOf`), its terms' buffer in RBX (31), their capacity (ghost `pc`) and count (`pn`), its
fields (`DeltaF`, the last limb `pl`); `filled`'s length `j + 1` (`pk`). -/
def DeltaP (bks : List LeafBlock) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) (Lf1 Ld Lf2 L1 : List (BitVec 64 × Nat)) (j : Nat)
    (pc pn pl pk : Nat) : Prop :=
  L = Lf1 ++ Ld ++ Lf2 ++ L1 ∧ WinC bks L1 (Lf1 ++ Lf2) g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g pc).toNat (deltaOf bs j).terms ∧
    g pn = BitVec.ofNat 64 (deltaOf bs j).terms.size ∧ DeltaF g pl (deltaOf bs j) ∧ nextOf bs j = deltaOf bs j ∧
    g pk = g 1262 ∧ g 1013 = off (g 1020) (8 * (j + 1))

/-- The ghosts `DeltaP` reads. -/
def deltaPG (pc pn pl pk : Nat) : List Nat :=
  winCG ++ [31, pc, pn, pl, pk, 1002, 1003, 1008, 1009, 1010, 1011, 1013, 1020]

/-- `DeltaP` where its blocks' bytes are kept, the ghosts it reads as they were. -/
theorem DeltaP.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {Lf1 Ld Lf2 L1 : List (BitVec 64 × Nat)} {j : Nat}
    {pc pn pl pk : Nat} (h : DeltaP bks L g d w i Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1 j pc pn pl pk)
    (hg : ∀ q ∈ deltaPG pc pn pl pk, g' q = g q) (hnw : ∀ x ∈ L, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) :
    DeltaP bks L g' d' w i Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1 j pc pn pl pk := by
  obtain ⟨hL, hW, hD, h33, ⟨f8, f9, f10, f11, f2, f3, f34⟩, hn, h35, h13⟩ := h
  subst hL
  have e : ∀ q ∈ [31, pc, pn, pl, pk, 1002, 1003, 1008, 1009, 1010, 1011, 1013, 1020], g' q = g q :=
    fun q hq => hg q (List.mem_append_right _ hq)
  have ew : ∀ q ∈ winCG, g' q = g q := fun q hq => hg q (List.mem_append_left _ hq)
  have sub : ∀ {A : List (BitVec 64 × Nat)}, (∀ x ∈ A, x ∈ Lf1 ++ Ld ++ Lf2 ++ L1) →
      ∀ q, InBlk A q → d'.dmem.get? q = d.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  refine ⟨rfl, hW.keep ew (fun x hx => hnw x (by simp only [List.mem_append] at hx ⊢; tauto))
      (sub fun x hx => by simp [hx]) (sub fun x hx => by simp only [List.mem_append] at hx ⊢; tauto), ?_,
    by rw [e pn (by simp)]; exact h33,
    ⟨by rw [e 1008 (by simp)]; exact f8, by rw [e 1009 (by simp)]; exact f9, by rw [e 1010 (by simp)]; exact f10,
      by rw [e 1011 (by simp)]; exact f11, by rw [e 1002 (by simp)]; exact f2, by rw [e 1003 (by simp)]; exact f3,
      by rw [e pl (by simp)]; exact f34⟩, hn,
    by rw [e pk (by simp), ew 1262 (by simp [winCG])]; exact h35,
    by rw [e 1013 (by simp), e 1020 (by simp)]; exact h13⟩
  rw [e 31 (by simp), e pc (by simp)]
  exact hD.keep (fun x hx => hnw x (by simp [hx])) (sub fun x hx => by simp [hx])

/-- **The delta next, `filled` not full** (1971): `DeltaP` with the capacity in R12 (32), the count in R13 (33), the
last limb in R14 (34), `filled`'s length in R15 (35), below `filled`'s capacity. -/
def Q1971 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1, DeltaP bks L g d w i Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1 j 32 33 34 35 ∧
    j + 1 < (g 1260).toNat

/-- **`filled`'s slot `j + 1`** (1974): as at 1971; region 7 (ghost 113) the slot, `88 (j + 1)` past `filled`'s
buffer. -/
def Q1974 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1, DeltaP bks L g d w i Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1 j 32 33 34 35 ∧
    j + 1 < (g 1260).toNat ∧ g 113 = off (g 1261) (88 * (j + 1))

/-- **Window `j` done** (1985): `filled` the model's group's first `j + 2` blocks, its length (1262) `j + 2`; the
group's `Vec` and blocks (`GS'`); `group[j + 1]`'s slot at `104(%rsp)` (1013), `n - j` at `608(%rsp)` (1076). -/
def Q1985 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf L1, L = Lf ++ L1 ∧ GS' bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 2)) ∧
    g 1262 = BitVec.ofNat 64 (j + 2) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * (j + 1)) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j)

/-- **`filled` full, the delta next** (2185): `DeltaP` with the capacity in R13 (33), the count in R14 (34), the
last limb in R15 (35), `filled`'s length in 36; `filled` full; the delta's terms' block apart from `filled`'s buffer;
`filled`'s address, `2088(%rsp)`, in RDI (32). -/
def Q2185 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1, DeltaP bks L g d w i Ln ns p ks cap xs bs tq Lf1 Ld Lf2 L1 j 33 34 35 36 ∧
    g 1262 = g 1260 ∧ (∀ y ∈ Ld, Apart y.1 y.2 (g 1261) (88 * (g 1260).toNat)) ∧ g 32 = g 17 + BitVec.ofNat 64 2088

/-- **`filled` grown** (2186): as at 1971. -/
def Q2186 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := (Q1971 bks i j)

/-- The ghosts `Q1971` keeps from 2169. -/
def keep2169G : List Nat := winCG ++ [31, 32, 33, 1013, 1020]

theorem keep2169 : (keep2169G.all fun q =>
    !(([34, 35, 1002, 1003, 1008, 1009, 1010, 1011] : List Nat)).contains q) = true := by
  decide

/-- A limb of the delta's constant: `group[j + 1]`'s limb XOR `group[j]`'s. -/
theorem delta_limb {bs : List LeafBlock} {j q : Nat} {x y : BitVec 64}
    (hx : x = BitVec.ofNat 64 (limbW (bs.getD (j + 1) default).constPart q))
    (hy : y = BitVec.ofNat 64 (limbW (bs.getD j default).constPart q)) :
    x ^^^ y = BitVec.ofNat 64 (limbW (deltaOf bs j).constPart q) := by
  rw [hx, hy, xor_ofNat (limbW_lt _ _) (limbW_lt _ _), Nat.xor_comm]
  show _ = BitVec.ofNat 64 (limbW ((bs.getD j default).constPart + (bs.getD (j + 1) default).constPart) q)
  rw [limbW_add]

/-- **A block written** at `b`: its terms' `Vec` (capacity `tc`, buffer `tp`, the count), its fields, its constant's
limbs and its `onto` byte. -/
theorem block_at {d : DataMem} {b tp : BitVec 64} {lb : LeafBlock} {tc : Nat} (hcap : UsizeAt d b tc)
    (hptr : UsizeAt d (off b 8) tp.toNat) (hlen : UsizeAt d (off b 16) lb.terms.size) (hle : lb.terms.size ≤ tc)
    (h63 : 48 * tc < 2 ^ 64) (htp0 : tp ≠ 0) (htp8 : tp.toNat % 8 = 0)
    (hts : ∀ t (h : t < lb.terms.size), TermAt d (off tp (48 * t)) lb.terms[t])
    (h24 : UsizeAt d (off b 24) lb.side) (h32 : UsizeAt d (off b 32) lb.offset)
    (h40 : UsizeAt d (off b 40) lb.kappa) (h48 : UsizeAt d (off b 48) lb.rows)
    (hc : ∀ q < 3, UsizeAt d (off b (56 + 8 * q)) (limbW lb.constPart q))
    (h80 : BytesAt d (off b 80) [if lb.onto then 1 else 0]) : LeafBlockAt d b tp lb :=
  ⟨⟨⟨tc, hcap, hptr, hlen, hle, by omega, htp0, htp8⟩, hts⟩, h24, h32, h40, h48,
    usize_e fun q hq => by rw [off_off]; exact hc q hq, h80⟩

/-- **`filled` with a block more**: the blocks before kept (their bytes outside the new slot), the new block `b` at
slot `fs.length` with its terms in a block of `Lf'` (holding `Lf`'s) apart from `filled`'s. -/
theorem FilledIn.push {Lf Lf' : List (BitVec 64 × Nat)} {d d' : DataMem} {fp : BitVec 64} {fcap : Nat}
    {fs : List LeafBlock} (hF : FilledIn Lf d fp fcap fs) (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2) (hlt : fs.length < fcap)
    (hk : ∀ q, InBlk Lf q → (q.toNat < fp.toNat + 88 * fs.length ∨ fp.toNat + 88 * fs.length + 88 ≤ q.toNat) →
      d'.get? q = d.get? q)
    {tp : BitVec 64} {tc : Nat} {b : LeafBlock} (hb : LeafBlockAt d' (off fp (88 * fs.length)) tp b)
    (hu : UsizeAt d' (off fp (88 * fs.length)) tc) (hs : b.terms.size ≤ tc)
    (ht : tc = 0 ∨ (tp, 48 * tc) ∈ Lf' ∧ Apart tp (48 * tc) fp (88 * fcap)) (hsub : ∀ x ∈ Lf, x ∈ Lf') :
    FilledIn Lf' d' fp fcap (fs ++ [b]) := by
  obtain ⟨hm, hle, hbs⟩ := hF
  have hfw := hnw _ hm
  unfold NoWrap at hfw
  dsimp only at hfw
  refine ⟨hsub _ hm, by simp; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j fs.length with hj' | hj'
  · rw [List.getElem_append_left hj']
    obtain ⟨tp', tc', hlb, hu', hn, htc⟩ := hbs j hj'
    have hslot : ∀ o < 88, d'.get? (off fp (88 * j) + BitVec.ofNat 64 o) = d.get? (off fp (88 * j) + BitVec.ofNat 64
        o) :=
      fun o ho => by
        have e : (off fp (88 * j) + BitVec.ofNat 64 o).toNat = fp.toNat + 88 * j + o := by
          rw [toNat_add_ofNat _ _ (by rw [off_toNat (by omega)]; omega), off_toNat (by omega)]
        exact hk _ ⟨_, hm, by dsimp only; rw [e]; omega, by dsimp only; rw [e]; omega⟩ (by rw [e]; omega)
    refine ⟨tp', tc', lb_agree hlb hslot ?_, usize_move hu' fun o ho => hslot o (by omega), hn,
      htc.imp_right fun h => ⟨hsub _ h.1, h.2⟩⟩
    rcases htc with h0 | ⟨htm, hap⟩
    · intro o ho
      omega
    · have htw := hnw _ htm
      unfold NoWrap at htw
      dsimp only at htw
      unfold Apart at hap
      intro o ho
      have e : (tp' + BitVec.ofNat 64 o).toNat = tp'.toNat + o := toNat_add_ofNat _ _ (by omega)
      exact hk _ ⟨_, htm, by dsimp only; rw [e]; omega, by dsimp only; rw [e]; omega⟩ (by rw [e]; omega)
  · obtain rfl : j = fs.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨tp, tc, hb, hu, hs, ht⟩

open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt) in
/-- **A `LeafBlock` moved**: its 88 bytes from `a` at `b`, its terms' agreeing. -/
theorem lb_move {d d' : DataMem} {a b tp : BitVec 64} {lb : LeafBlock} (h : LeafBlockAt d a tp lb)
    (ha : Moved d a d' b 88) (ht : Agree d d' tp (48 * lb.terms.size)) : LeafBlockAt d' b tp lb := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨vec_move h0.1 (ha.head (by omega)), termbuf_move h0.2 ht⟩, usize_move h1 (ha.sub (by omega)),
    usize_move h2 (ha.sub (by omega)), usize_move h3 (ha.sub (by omega)), usize_move h4 (ha.sub (by omega)),
    bytes_move h5 (ha.sub (by simp [LayoutTables.E_toBytes_length])), bytes_move h6 (ha.sub (by simp))⟩

/-- **`filled` grown**: its buffer's bytes moved from `fp` to `np` of a capacity `ncap` at least `fcap`, its blocks'
terms' kept, in blocks of `Lf'` apart from the new buffer. -/
theorem FilledIn.moved {Lf Lf' : List (BitVec 64 × Nat)} {d d' : DataMem} {fp np : BitVec 64} {fcap ncap : Nat}
    {fs : List LeafBlock} (hF : FilledIn Lf d fp fcap fs) (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2)
    (hmv : Moved d fp d' np (88 * fcap))
    (hk : ∀ y ∈ Lf, y ≠ (fp, 88 * fcap) → ∀ q : BitVec 64, y.1.toNat ≤ q.toNat → q.toNat < y.1.toNat + y.2 →
      d'.get? q = d.get? q)
    (hnew : (np, 88 * ncap) ∈ Lf') (hle : fcap ≤ ncap) (hsub : ∀ y ∈ Lf, y ≠ (fp, 88 * fcap) → y ∈ Lf')
    (hap : ∀ y ∈ Lf, y ≠ (fp, 88 * fcap) → Apart y.1 y.2 np (88 * ncap)) : FilledIn Lf' d' np ncap fs := by
  obtain ⟨-, hlen, hbs⟩ := hF
  refine ⟨hnew, by omega, fun j hj => ?_⟩
  obtain ⟨tp, tc, hlb, hu, hn, htc⟩ := hbs j hj
  have hsl : Moved d (off fp (88 * j)) d' (off np (88 * j)) 88 := hmv.sub (by omega)
  have hne : tc ≠ 0 → (tp, 48 * tc) ∈ Lf → Apart tp (48 * tc) fp (88 * fcap) → (tp, 48 * tc) ≠ (fp, 88 * fcap) :=
    fun h0 _ hap' he => by
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      unfold Apart at hap'
      omega
  by_cases h0 : tc = 0
  · exact ⟨tp, tc, lb_move hlb hsl fun o ho => by omega, usize_move hu (hsl.head (by omega)), hn, .inl h0⟩
  obtain ⟨htm, hap'⟩ := htc.resolve_left h0
  have hy := hne h0 htm hap'
  have htw := hnw _ htm
  unfold NoWrap at htw
  dsimp only at htw
  refine ⟨tp, tc, lb_move hlb hsl fun o ho => ?_, usize_move hu (hsl.head (by omega)), hn,
    .inr ⟨hsub _ htm hy, hap _ htm hy⟩⟩
  have e : (tp + BitVec.ofNat 64 o).toNat = tp.toNat + o := toNat_add_ofNat _ _ (by omega)
  exact hk _ htm hy _ (by dsimp only; rw [e]; omega) (by dsimp only; rw [e]; omega)

/-- **A block erased** from `filled`'s blocks `Lf1 ++ Lf2` (not from `Ld`): the blocks keep their shape. -/
theorem erase_mid {Lf1 Ld Lf2 L1 : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hx : x ∈ Lf1 ++ Lf2)
    (hd : x ∉ Ld) :
    ∃ A B, (Lf1 ++ Ld ++ Lf2 ++ L1).erase x = A ++ Ld ++ B ++ L1 ∧ (∀ y ∈ A ++ B, y ∈ Lf1 ++ Lf2) ∧
      ∀ y ∈ Lf1 ++ Lf2, y ≠ x → y ∈ A ++ B := by
  by_cases h1 : x ∈ Lf1
  · refine ⟨Lf1.erase x, Lf2, ?_, fun y hy => ?_, fun y hy hne => ?_⟩
    · rw [List.erase_append_left _ (by simp [h1]), List.erase_append_left _ (by simp [h1]),
        List.erase_append_left _ h1]
    · simp only [List.mem_append] at hy ⊢
      exact hy.imp_left List.mem_of_mem_erase
    · simp only [List.mem_append] at hy ⊢
      exact hy.imp_left (List.mem_erase_of_ne hne).mpr
  · have h2 : x ∈ Lf2 := (List.mem_append.mp hx).resolve_left h1
    refine ⟨Lf1, Lf2.erase x, ?_, fun y hy => ?_, fun y hy hne => ?_⟩
    · rw [List.erase_append_left _ (by simp [h2]), List.erase_append_right _ (by simp [h1, hd])]
    · simp only [List.mem_append] at hy ⊢
      exact hy.imp_right List.mem_of_mem_erase
    · simp only [List.mem_append] at hy ⊢
      exact hy.imp_right (List.mem_erase_of_ne hne).mpr

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The pair's words** at 2169: `group[j + 1]`'s terms' count (region 7), its fields (region 8) and the delta's
constant's limbs, `group[j + 1]`'s XOR `group[j]`'s (regions 8 and 9). -/
theorem pair_loads {g : Nat → BitVec 64} {d : MachineData} {L1 Lf : List (BitVec 64 × Nat)} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j : Nat}
    (hW : WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j) (h121 : g 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0))
    (h122 : g 122 = g 121) :
    ((c2169.envAt k g d).load 7 16 8).toNat = (bs.getD (j + 1) default).terms.size ∧
      ((c2169.envAt k g d).load 8 24 8).toNat = (deltaOf bs j).side ∧
      ((c2169.envAt k g d).load 8 32 8).toNat = (deltaOf bs j).offset ∧
      ((c2169.envAt k g d).load 8 40 8).toNat = (deltaOf bs j).kappa ∧
      ((c2169.envAt k g d).load 8 48 8).toNat = (deltaOf bs j).rows ∧
      ∀ q < 3, BinOp.apply .xor .W64 ((c2169.envAt k g d).load 8 (56 + 8 * q) 8)
        ((c2169.envAt k g d).load 9 (56 + 8 * q) 8) = BitVec.ofNat 64 (limbW (deltaOf bs j).constPart q) := by
  set env := c2169.envAt k g d with henv
  have hrsA : c2169.rs = rsF ++ [(121, 88), (122, 88), (1029, 88)] := rfl
  have hb := hW.1.2.1
  have hj := hW.2.2.2.2.1
  have h29 := hW.2.2.2.2.2.2
  have hxl : bs.length = xs.length := hb.1
  obtain ⟨hlb1, -⟩ := hb.2 (j + 1) (by omega)
  obtain ⟨hlb0, -⟩ := hb.2 j (by omega)
  have reg : ∀ r jr : Nat, (c2169.regions g)[r]? = some (g jr, 88) → env.regions[r]? = some (g jr, 88) := fun _ _ h => h
  have hb7 : env.base 7 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (reg 7 121 (by rw [Cut.regions_get, hrsA, rsF_eq]; rfl)), h121]
  have hb8 : env.base 8 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (reg 8 122 (by rw [Cut.regions_get, hrsA, rsF_eq]; rfl)), h122, h121]
  have hb9 : env.base 9 = BitVec.ofNat 64 (xs.getD j 0) := by
    rw [Env.base_eq (reg 9 1029 (by rw [Cut.regions_get, hrsA, rsF_eq]; rfl)), h29]
  have hlb7 := hlb1
  rw [← hb7] at hlb7
  rw [← hb8] at hlb1
  rw [← hb9] at hlb0
  obtain ⟨-, l16, -⟩ := lb_loads (env := env) hlb7
  obtain ⟨-, -, l24, l32, l40, l48, l56, l64, l72⟩ := lb_loads (env := env) hlb1
  obtain ⟨-, -, -, -, -, -, m56, m64, m72⟩ := lb_loads (env := env) hlb0
  have e1 : bs.getD (j + 1) default = bs[j + 1] := getD_lt default (by omega)
  have e0 : bs.getD j default = bs[j] := getD_lt default (by omega)
  have hn1 : bs[j + 1].terms.size < 2 ^ 64 := by
    obtain ⟨⟨⟨c, -, -, hn, -⟩, -⟩, -⟩ := hlb1
    exact hn.1
  refine ⟨by rw [l16, toNat_ofNat_lt hn1, e1], by rw [l24, toNat_ofNat_lt hlb1.2.1.1, ← e1]; rfl,
    by rw [l32, toNat_ofNat_lt hlb1.2.2.1.1, ← e1]; rfl, by rw [l40, toNat_ofNat_lt hlb1.2.2.2.1.1, ← e1]; rfl,
    by rw [l48, toNat_ofNat_lt hlb1.2.2.2.2.1.1, ← e1]; rfl, fun q hq => ?_⟩
  rw [xor_eq]
  interval_cases q
  · exact delta_limb (by rw [l56, e1]) (by rw [m56, e0])
  · exact delta_limb (by rw [l64, e1]) (by rw [m64, e0])
  · exact delta_limb (by rw [l72, e1]) (by rw [m72, e0])

/-- **The delta smaller, `filled` not full** (2169 to 1971): the delta's fields read. -/
theorem e2169_1971 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
      (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2169 l2169_1971 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2169.envAt k g st.data) k st') (hne : g 1262 ≠ g 1260)
    (hlt : (g 33).toNat < ((c2169.envAt k g st.data).load 7 16 8).toNat) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971 (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j))
      (gOf (sigmaOf c2169 c1971 lf.S) (c2169.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1971.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hW, hD, h33, h121, h122, h13⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2169 c1971 lf.S) (c2169.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ keep2169G, g' q = g q := keepG hσ _ keep2169
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨l16, l24, l32, l40, l48, lc⟩ := pair_loads (k := k) (d := st.data) hW h121 h122
  have hsz : (deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size := by
    have := hD.1
    have := hD.2.1
    rw [h33, l16, toNat_ofNat_lt (by omega)] at hlt
    exact hlt
  refine ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, [], Ld, Lf, L1, ⟨rfl,
    hW.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq)))),
    by rw [hkp 31 (by simp [keep2169G]), hkp 32 (by simp [keep2169G])]
       exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq)),
    by rw [hkp 33 (by simp [keep2169G])]; exact h33,
    ⟨by rw [hg', hσ]; exact l24, by rw [hg', hσ]; exact l32, by rw [hg', hσ]; exact l40, by rw [hg', hσ]; exact l48,
      by rw [hg', hσ]; exact lc 0 (by decide), by rw [hg', hσ]; exact lc 1 (by decide),
      by rw [hg', hσ]; exact lc 2 (by decide)⟩, by simp only [nextOf, hsz, ↓reduceIte],
    by rw [hkp 1262 (by simp [keep2169G, winCG]), hg', hσ]; rfl,
    by rw [hkp 1013 (by simp [keep2169G]), hkp 1020 (by simp [keep2169G]), h13]⟩,
    by
      rw [hkp 1260 (by simp [keep2169G, winCG])]
      have hle := hW.2.2.1.2.1
      have hj := hW.2.2.2.2.1
      rw [List.length_take, filledOf_length] at hle
      refine Nat.lt_of_le_of_ne (by omega) fun he => hne ?_
      rw [hW.2.2.2.1, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- The ghosts `Q2185` keeps from 2169. -/
def keep2185G : List Nat := winCG ++ [17, 31, 1013, 1020]

omit [Host] in
theorem keep2185 : (keep2185G.all fun q =>
    !(([32, 33, 34, 35, 36, 1002, 1003, 1008, 1009, 1010, 1011] : List Nat)).contains q) = true := by
  decide

/-- **The delta smaller, `filled` full** (2169 to 2185): the delta's fields read, `grow_one(&filled)` next. -/
theorem e2169_2185 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
      (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2169 l2169_2185 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2169.envAt k g st.data) k st') (heq : g 1262 = g 1260)
    (hlt : (g 33).toNat < ((c2169.envAt k g st.data).load 7 16 8).toNat) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2185 (BaseB rt S σ0 m0 a c2185 (Q2185 bks i j))
      (gOf (sigmaOf c2169 c2185 lf.S) (c2169.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2185.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hW, hD, h33, h121, h122, h13⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2169 c2185 lf.S) (c2169.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ keep2185G, g' q = g q := keepG hσ _ keep2185
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨l16, l24, l32, l40, l48, lc⟩ := pair_loads (k := k) (d := st.data) hW h121 h122
  have hsz : (deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size := by
    have := hD.1
    have := hD.2.1
    rw [h33, l16, toNat_ofNat_lt (by omega)] at hlt
    exact hlt
  have k1260 := hkp 1260 (by simp [keep2185G, winCG])
  have k1261 := hkp 1261 (by simp [keep2185G, winCG])
  have k1262 := hkp 1262 (by simp [keep2185G, winCG])
  have hapd : ∀ y ∈ Ld, Apart y.1 y.2 (g 1261) (88 * (g 1260).toNat) := fun y hy =>
    (List.pairwise_append.mp (List.pairwise_append.mp hs'.2.2.1.1).1).2.2 y hy _ hW.2.2.1.1
  have hb0 : (c2169.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := rfl
  refine ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, [], Ld, Lf, L1, ⟨rfl,
    hW.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq)))),
    by rw [hkp 31 (by simp [keep2185G]), show g' 33 = g 32 by rw [hg', hσ]; rfl]
       exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq)),
    by rw [show g' 34 = g 33 by rw [hg', hσ]; rfl]; exact h33,
    ⟨by rw [hg', hσ]; exact l24, by rw [hg', hσ]; exact l32, by rw [hg', hσ]; exact l40, by rw [hg', hσ]; exact l48,
      by rw [hg', hσ]; exact lc 0 (by decide), by rw [hg', hσ]; exact lc 1 (by decide),
      by rw [hg', hσ]; exact lc 2 (by decide)⟩, by simp only [nextOf, hsz, ↓reduceIte],
    by rw [k1262, hg', hσ]; rfl,
    by rw [hkp 1013 (by simp [keep2185G]), hkp 1020 (by simp [keep2185G]), h13]⟩,
    by rw [k1262, k1260]; exact heq, by rw [k1261, k1260]; exact hapd, ?_⟩
  rw [hkp 17 (by simp [keep2185G]), hg', hσ]
  show (c2169.envAt k g st.data).base 0 + BitVec.ofInt 64 2088 = _
  rw [Env.base_eq hb0]
  rfl

/-- **`grow_one(&filled)`** (2185 to 2186): `filled`'s buffer grown, its blocks moved, room for the delta. -/
theorem e2185_2186 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2185
      (BaseB rt S σ0 m0 a c2185 (Q2185 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2185 l2185_2186 lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2185.envAt k g st.data) k st1) (hstop : lf.stop = .call leafBlockGrowOneLabel 2186) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2186
      (BaseB rt S σ0 m0 a c2186 (Q2186 bks i j)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma rfl hok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h32⟩ := hA.p
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 2088 :=
    (hl.1.regs .rdi _ (leafOk_call_arg hok List.mem_cons_self)).trans h32
  -- `filled` not empty: its capacity `j + 1`
  have hpos : ∀ σ L, (Q2185 bks i j) σ L g st.data → g 1260 ≠ 0 ∧ ∃ j, (g 1260).toNat = j + 1 := fun σ L hq => by
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, ⟨-, hW, -⟩, heq, -⟩ := hq
    have hj := hW.2.2.2.2.1
    have h62 : g 1260 = BitVec.ofNat 64 (j + 1) := heq ▸ hW.2.2.2.1
    have hl64 : j + 1 < 2 ^ 64 := by
      have hle := hW.2.2.1.2.1
      rw [List.length_take, filledOf_length] at hle
      have := (g 1260).isLt
      omega
    refine ⟨fun h0 => ?_, j, by rw [h62, toNat_ofNat_lt hl64]⟩
    have := congrArg BitVec.toNat (h62.symm.trans h0)
    rw [toNat_ofNat_lt hl64] at this
    exact absurd this (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  -- no `CapacityOverflow`: `filled` holds at most the group's `201` blocks
  have hfits : GrowOneFitsB 88 8 ⟨g 1260, g 1261⟩ := by
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, ⟨-, hW, -⟩, heq, -⟩ := hq
    have h62 : g 1260 = BitVec.ofNat 64 (j + 1) := heq ▸ hW.2.2.2.1
    have hb := hW.1.bs_le
    have hj := hW.2.2.2.2.1
    exact growOneFitsB_of (by show (g 1260).toNat = j + 1; rw [h62, toNat_ofNat_lt (by omega)]) (by omega)
  refine grown_stepB (sz := 88) (align := 8) (o := 2088) (gc := 1260) (gp := 1261)
    (Pre := fun σ hd => GrowOnePreFor 88 rt Sr σ hd) (Post := fun σ hd => GrowOnePostFor 88 8 rt Sr σ hd)
    (Fits := fun hd _ => GrowOneFitsB 88 8 hd) h hSr (fun σ hd => SpecOrStop.inB (hgrow σ hd) _)
    hA (List.append_nil _).symm rfl (by decide) (by decide) (by decide) (by decide) (by decide) hok hl hstop rfl rfl
    rfl rfl rfl rfl (List.append_nil _).symm (List.append_nil _).symm rfl
    (fun σ L hq => ?_) hrdi hfits
    (fun σ hdf hrt hraw h63 hbl hdis hno hgot => ⟨hdf, hrt, hraw, h63, hbl, hdis, hno, hgot⟩)
    (fun σ d2 hq => GrownPost.mono (fun c (hc : c = max (2 * (g 1260).toNat) 4) => by
      rw [hc]
      rcases Nat.lt_or_ge (g 1260).toNat 4 with h4 | h4
      · exact Nat.lt_of_lt_of_le h4 (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)) hq) ?_
  · obtain ⟨hc0, -⟩ := hpos σ L hq
    obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, ⟨hL, hW, -⟩, -⟩ := hq
    intro x hx
    rw [block_pos hc0, List.mem_singleton] at hx
    subst hx
    rw [hL]
    have := hW.2.2.1.1
    simp only [List.mem_append] at this ⊢
    tauto
  intro st2 σ σ' L h' hq hs2 hkeep hkB hroom hcap' hby hmap hnwL hnwN hal g1260 g1261
  obtain ⟨hc0, j0, hj0⟩ := hpos σ L hq
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, ⟨hL, hW, hD, h33, hdf, hn, h35, h13⟩, heq,
    hapd, -⟩ := hq
  obtain ⟨hG, h12, hF, h62, hj, h76, h29⟩ := hW
  have hcj : (g 1260).toNat = j + 1 := by
    have hle := hF.2.1
    rw [List.length_take, filledOf_length] at hle
    have := (g 1260).isLt
    rw [← heq, h62, toNat_ofNat_lt (by omega)]
  set x := (g 1261, 88 * (g 1260).toNat) with hx
  have hxm : x ∈ Lf1 ++ Lf2 := hF.1
  have hxd : x ∉ Ld := fun hm => by
    have := hapd x hm
    unfold Apart at this
    dsimp only [x] at this
    omega
  obtain ⟨A, B, herase, hAB, hBA⟩ := erase_mid (Ld := Ld) (L1 := L1) hxm hxd
  have hfl : [x].foldl List.erase L = A ++ Ld ++ B ++ L1 := by rw [hL]; exact herase
  rw [block_pos hc0, hfl] at hs2 hkeep ⊢
  simp only [CallB.ghosts] at g1260 g1261 ⊢
  rw [hσ] at g1260 g1261 ⊢
  set g' := gC [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)] []
    [(0, 2088, 1260), (0, 2096, 1261)] (c2185.envAt k g st.data) st2.data with hg'
  have gs : g' 31 = g 31 ∧ g' 32 = g 33 ∧ g' 33 = g 34 ∧ g' 34 = g 35 ∧ g' 35 = g 36 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hkp : ∀ q ∈ gsG' ++ [1002, 1003, 1008, 1009, 1010, 1011, 1012, 1013, 1020, 1029, 1076, 1262], g' q = g q :=
    fun q hq => by
      have hne : 35 < q ∧ q ≠ 1260 ∧ q ≠ 1261 := by
        simp only [gsG', gctxG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      have hnone : ([(0, 2088, 1260), (0, 2096, 1261)] : List (Nat × Nat × Nat)).find? (fun x => x.2.2 == q) =
          none := by
        simp only [List.find?, beq_false_of_ne (Ne.symm hne.2.1), beq_false_of_ne (Ne.symm hne.2.2)]
      rw [hg']
      unfold gC
      rw [hnone]
      refine sv_eval_of (fun x hx => ?_) _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  -- the blocks' bytes
  have hLx : ∀ y ∈ A ++ Ld ++ B ++ L1, y ∈ L := fun y hy => by
    rw [← hfl] at hy
    simp only [List.foldl_cons, List.foldl_nil] at hy
    exact List.mem_of_mem_erase hy
  have hk2 : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ A ++ Ld ++ B ++ L1) →
      ∀ q, InBlk Y q → st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hkeep q (inBlk_sub hs hq)
  have hcap64 := h'.cap.isLt
  have hncap : (g' 1260).toNat = h'.cap.toNat := by rw [g1260, toNat_ofNat_lt hcap64]
  have hpr := hs2.2.2.1.1
  rw [List.pairwise_cons] at hpr
  -- `filled` grown
  have hxL : x ∈ L := by
    rw [hL]
    simp only [List.mem_append] at hxm ⊢
    tauto
  have hxw := hnwL x hxL
  unfold NoWrap at hxw
  dsimp only [x] at hxw
  have hmv : Moved st.data.dmem (g 1261) st2.data.dmem h'.ptr (88 * (g 1260).toNat) := fun o ho => by
    rw [moved_of_bytes hby hmap o ho]
    exact hkB _ ⟨x, hxL, by dsimp only [x]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by dsimp only [x]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hF' : FilledIn ((h'.ptr, 88 * h'.cap.toNat) :: A ++ B) st2.data.dmem h'.ptr h'.cap.toNat
      ((filledOf bs).take (j + 1)) :=
    hF.moved (fun y hy => hnwL y (by rw [hL]; simp only [List.mem_append] at hy ⊢; tauto)) hmv
      (fun y hy hne q h1 h2 => hk2 (Y := [y]) (fun z hz => by
        rw [List.mem_singleton] at hz
        subst hz
        have := hBA _ hy hne
        simp only [List.mem_append] at this ⊢
        tauto) q ⟨y, List.mem_singleton_self _, h1, h2⟩) List.mem_cons_self (by omega)
      (fun y hy hne => List.mem_cons_of_mem _ (hBA y hy hne))
      (fun y hy hne => Apart.symm' (hpr.1 y (by
        have := hBA y hy hne
        simp only [List.mem_append] at this ⊢
        tauto)))
  refine ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, (h'.ptr, 88 * h'.cap.toNat) :: A, Ld, B, L1, ⟨rfl,
    ⟨GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) (hk2 fun y hy => by simp [hy]),
      (hkp 1012 (by simp)).trans h12, by rw [g1261, hncap]; exact hF', (hkp 1262 (by simp)).trans h62, hj,
      (hkp 1076 (by simp)).trans h76, (hkp 1029 (by simp)).trans h29⟩,
    by rw [gs.1, gs.2.1]; exact hD.keep (fun y hy => hnwL y (hLx y (by simp [hy]))) (hk2 fun y hy => by simp [hy]),
    gs.2.2.1.trans h33, ?_, hn, by rw [gs.2.2.2.2, hkp 1262 (by simp)]; exact h35,
    by rw [hkp 1013 (by simp), hkp 1020 (by simp)]; exact h13⟩, by rw [hncap]; omega⟩
  obtain ⟨f8, f9, f10, f11, f2, f3, f35⟩ := hdf
  exact ⟨by rw [hkp 1008 (by simp)]; exact f8, by rw [hkp 1009 (by simp)]; exact f9,
    by rw [hkp 1010 (by simp)]; exact f10, by rw [hkp 1011 (by simp)]; exact f11,
    by rw [hkp 1002 (by simp)]; exact f2, by rw [hkp 1003 (by simp)]; exact f3, gs.2.2.2.1.trans f35⟩

/-- **`filled` grown** (2186 to 1971). -/
theorem e2186_1971 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2186
      (BaseB rt S σ0 m0 a c2186 (Q2186 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2186 l2186_1971 lf = true)
    {st' : MachineState} (hl : lf.Holds (c2186.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971 (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j))
      (gOf (sigmaOf c2186 c1971 lf.S) (c2186.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1971.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, hP, hlt⟩ := hq
  have hkp : ∀ q ∈ deltaPG 32 33 34 35, gOf (sigmaOf c2186 c1971 lf.S) (c2186.envAt k g st.data) q = g q :=
    keepG hσ _ (by decide)
  exact ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1,
    hP.keep hkp (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hk, by rw [hkp 1260 (by simp [deltaPG, winCG])]; exact hlt⟩

/-- **A leaf that writes the frame and region 7's first `N` bytes** at `b7` keeps the bytes of `L` outside them. -/
theorem kept_slotN (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) (hB : Blocks σ0 m0 σ st'.data L)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limOf Sy) = true)
    (hl : LimOk A entryB (limOf Sy) = true) {N : Nat}
    (h7 : (limOf Sy).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ N))) = true) {b7 : BitVec 64} {n7 : Nat}
    (hb7 : (A.regions g)[7]? = some (b7, n7)) {q : BitVec 64} (hq : InBlk L q)
    (hout : q.toNat < b7.toNat ∨ b7.toNat + N ≤ q.toNat) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  kept_out h hS hA hreg hB hm hw hl hq fun r hr hr0 b sz hb hin => by
    have := List.all_eq_true.mp h7 r hr
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨he, hle⟩ := this.resolve_left hr0
    rw [he, hb7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega

/-- **`filled`'s slot `j + 1`** (1971 to 1974): region 7 at `filled`'s buffer plus `88 (j + 1)`. -/
theorem e1971_1974 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971
      (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1971 l1971_1974 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1971.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1974 (BaseB rt S σ0 m0 a c1974 (Q1974 bks i j))
      (gOf (sigmaOf c1971 c1974 lf.S) (c1971.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1974.rs = rsF ++ [(113, 88)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, hP, hlt⟩ := hq
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c1971 c1974 lf.S) (c1971.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ deltaPG 32 33 34 35, g' q = g q := keepG hσ _ (by decide)
  have hP' := hP.keep hkp hnw hk
  obtain ⟨hL, hW, -, -, -, -, h35, -⟩ := hP
  obtain ⟨-, -, hF, h62, -⟩ := hW
  have hm := hF.1
  have hmL : (g 1261, 88 * (g 1260).toNat) ∈ L := by
    rw [hL]
    simp only [List.mem_append] at hm ⊢
    tauto
  have hfw := hnw _ hmL
  unfold NoWrap at hfw
  dsimp only at hfw
  have g113 : g' 113 = off (g 1261) (88 * (j + 1)) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1261) (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 88)) = _
    rw [add_eq, mul_eq, h35, h62, off, ← BitVec.ofNat_mul, Nat.mul_comm]
  have t113 : (g' 113).toNat = (g 1261).toNat + 88 * (j + 1) := by rw [g113]; exact off_toNat (by omega)
  have hin : InL L (g' 113) 88 := ⟨_, hmL, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl (by rw [hg', hσ]; exact (add_eq _ _).symm ▸ rfl),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, hP',
    by rw [hkp 1260 (by simp [deltaPG, winCG])]; exact hlt, by rw [g113, hkp 1261 (by simp [deltaPG, winCG])]⟩

/-- **Window `j`'s delta written into `filled`** (1974 to 1985): `filled` the model's group's first `j + 2` blocks. -/
theorem e1974_1985 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1974
      (BaseB rt S σ0 m0 a c1974 (Q1974 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1974 l1974_1985 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1974.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985 (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j))
      (gOf (sigmaOf c1974 c1985 lf.S) (c1974.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hws := leafOk_edge_ws hok
  have hrsA : c1974.rs = rsF ++ [(113, 88)] := rfl
  have hrs : c1985.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1, Ld, Lf2, L1, ⟨hL, hW, hD, h33, hdf, hn, h35, h13⟩, hlt,
    h113⟩ := hq
  subst hL
  obtain ⟨hG, h12, hF, h62, hj, h76, -⟩ := hW
  obtain ⟨f8, f9, f10, f11, f2, f3, f34⟩ := hdf
  set env := c1974.envAt k g st.data with henv
  set g' := gOf (sigmaOf c1974 c1985 lf.S) env with hg'
  have hB := hs'.2.2.1
  have hnw : ∀ x ∈ Lf1 ++ Ld ++ Lf2 ++ L1, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hm := hF.1
  set fp := g 1261 with hfp
  set fcap := (g 1260).toNat with hfcap
  have hsubL : ∀ {A : List (BitVec 64 × Nat)}, (∀ x ∈ A, x ∈ Lf1 ++ Ld ++ Lf2 ++ L1) →
      ∀ q, InBlk A q → InBlk (Lf1 ++ Ld ++ Lf2 ++ L1) q := fun hs q hq => inBlk_sub hs hq
  have hmf : ∀ x ∈ Lf1 ++ Lf2, x ∈ Lf1 ++ Ld ++ Lf2 ++ L1 := fun x hx => by
    simp only [List.mem_append] at hx ⊢
    tauto
  have hfw := hnw _ (hmf _ hm)
  unfold NoWrap at hfw
  dsimp only at hfw
  have t113 : (g 113).toNat = fp.toNat + 88 * (j + 1) := by rw [h113]; exact off_toNat (by omega)
  -- the blocks other than `filled`'s apart from it
  have hapd : ∀ x ∈ Ld, Apart x.1 x.2 fp (88 * fcap) := by
    have hpr := hB.1
    rw [List.append_assoc (Lf1 ++ Ld)] at hpr
    exact fun x hx => apart_mid hpr x hx _ (by
      simp only [List.mem_append] at hm ⊢
      tauto)
  have hap1 : ∀ x ∈ L1, Apart x.1 x.2 fp (88 * fcap) := fun x hx => by
    have hpr := hB.1
    rw [List.pairwise_append] at hpr
    exact Apart.symm' (hpr.2.2 _ (by simp only [List.mem_append] at hm ⊢; tauto) x hx)
  have hb7 : (c1974.regions g)[7]? = some (g 113, 88) := region7 hrsA g
  have h7 : (limOf lf.S).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 88))) = true := by
    rw [show limOf lf.S = lf.S.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slotN h hS hA hreg hB hl.1 hw hlim h7 hb7 (q := q) hq hout
  have hout : ∀ x ∈ Ld ++ L1, ∀ q : BitVec 64, x.1.toNat ≤ q.toNat → q.toNat < x.1.toNat + x.2 →
      q.toNat < (g 113).toNat ∨ (g 113).toNat + 88 ≤ q.toNat := fun x hx q h1 h2 => by
    have hap : Apart x.1 x.2 fp (88 * fcap) := (List.mem_append.mp hx).elim (hapd x) (hap1 x)
    unfold Apart at hap
    rw [t113]
    omega
  have hkd : ∀ q, InBlk Ld q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨x, hx, h1, h2⟩ =>
    hkept q (hsubL (fun y hy => by simp [hy]) q ⟨x, hx, h1, h2⟩) (hout x (by simp [hx]) q h1 h2)
  have hk1 : ∀ q, InBlk L1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨x, hx, h1, h2⟩ =>
    hkept q (hsubL (fun y hy => by simp [hy]) q ⟨x, hx, h1, h2⟩) (hout x (by simp [hx]) q h1 h2)
  -- the ghosts kept
  have hkp : ∀ q ∈ gsG' ++ [1012, 1013, 1020, 1076, 1260, 1261], g' q = g q := keepG hσ _ (by decide)
  -- the new block's words
  have hwN : ∀ x ∈ lf.S.mem, Newest lf.S.mem x = true := fun x hx => by
    rw [hws] at hx ⊢
    revert x
    decide
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 88 → ⟨7, o, 8, v⟩ ∈ lf.S.mem →
      UsizeAt st'.data.dmem (off (g 113) o) (v.eval env).toNat :=
    fun ho hv => usize_w hl.1 hb7 ho (hwN _ hv)
  have hsz := hD.1
  have h48 := hD.2.1
  have hn64 : (deltaOf bs j).terms.size < 2 ^ 64 := by omega
  have hcap := u (o := 0) (v := .var 32) (by decide) (by rw [hws]; simp)
  rw [off, BitVec.add_zero] at hcap
  have hptr := u (o := 8) (v := .var 31) (by decide) (by rw [hws]; simp)
  have hlen := u (o := 16) (v := .var 33) (by decide) (by rw [hws]; simp)
  have hside := u (o := 24) (v := .var 1008) (by decide) (by rw [hws]; simp)
  have hoff := u (o := 32) (v := .var 1009) (by decide) (by rw [hws]; simp)
  have hkap := u (o := 40) (v := .var 1010) (by decide) (by rw [hws]; simp)
  have hrow := u (o := 48) (v := .var 1011) (by decide) (by rw [hws]; simp)
  have hc0 := u (o := 56) (v := .var 1002) (by decide) (by rw [hws]; simp)
  have hc1 := u (o := 64) (v := .var 1003) (by decide) (by rw [hws]; simp)
  have hc2 := u (o := 72) (v := .var 34) (by decide) (by rw [hws]; simp)
  have hon := byte_w hl.1 hb7 (o := 80) (v := 1) (by decide) (by decide) (hwN _ (by rw [hws]; simp))
  have ev : ∀ n, env.vars n = g n := fun _ => rfl
  simp only [Sym.eval, ev] at hcap hptr hlen hside hoff hkap hrow hc0 hc1 hc2
  -- the delta's terms kept
  have hts : ∀ t (ht : t < (deltaOf bs j).terms.size),
      TermAt st'.data.dmem (off (g 31) (48 * t)) (deltaOf bs j).terms[t] := by
    refine termbuf_move hD.2.2.2 fun o ho => hkd _ ?_
    rcases hD.2.2.1 with ⟨h0, -⟩ | ⟨-, hLd, -⟩
    · rw [h0] at hsz
      omega
    · have hx := hnw (g 31, 48 * (g 32).toNat) (by rw [hLd]; simp)
      unfold NoWrap at hx
      dsimp only at hx
      exact ⟨_, by rw [hLd]; exact List.mem_cons_self, by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have htp : g 31 ≠ 0 ∧ (g 31).toNat % 8 = 0 := by
    rcases hD.2.2.1 with ⟨-, -, h8⟩ | ⟨-, -, h0, h8⟩
    · rw [h8]; exact ⟨by decide, rfl⟩
    · exact ⟨h0, h8⟩
  have hlb : LeafBlockAt st'.data.dmem (g 113) (g 31) (deltaOf bs j) :=
    block_at hcap hptr (by rw [h33, toNat_ofNat_lt hn64] at hlen; exact hlen) hsz h48 htp.1 htp.2 hts
      (by rw [f8] at hside; exact hside) (by rw [f9] at hoff; exact hoff) (by rw [f10] at hkap; exact hkap)
      (by rw [f11] at hrow; exact hrow)
      (fun q hq => by
        interval_cases q
        · rw [f2, toNat_ofNat_lt (limbW_lt _ _)] at hc0; exact hc0
        · rw [f3, toNat_ofNat_lt (limbW_lt _ _)] at hc1; exact hc1
        · rw [f34, toNat_ofNat_lt (limbW_lt _ _)] at hc2; exact hc2)
      (by exact hon)
  -- `filled` with the delta
  have hjl : j + 1 < bs.length := hj
  have hfl : ((filledOf bs).take (j + 1)).length = j + 1 := by
    rw [List.length_take, filledOf_length]; omega
  have hF2 : FilledIn (Lf1 ++ Ld ++ Lf2) st'.data.dmem fp fcap ((filledOf bs).take (j + 2)) := by
    rw [filledOf_take_succ hjl, hn]
    refine FilledIn.push hF (fun x hx => hnw x (hmf x hx)) (by rw [hfl]; omega) (fun q hq hout' => ?_)
      (by rw [hfl, ← h113]; exact hlb) (by rw [hfl, ← h113]; exact hcap) hsz ?_ fun x hx => by
        simp only [List.mem_append] at hx ⊢
        tauto
    · exact hkept q (hsubL hmf q hq) (by rw [t113, ← hfl]; exact hout')
    · rcases hD.2.2.1 with ⟨h0, -⟩ | ⟨-, hLd, -⟩
      · exact .inl h0
      · exact .inr ⟨by rw [hLd]; simp, hapd _ (by rw [hLd]; exact List.mem_cons_self)⟩
  refine ⟨(reg0 (L := Lf1 ++ Ld ++ Lf2 ++ L1) hrs).1, (reg0 (L := Lf1 ++ Ld ++ Lf2 ++ L1) hrs).2,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lf1 ++ Ld ++ Lf2, L1,
    j, rfl,
    GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) hk1, (hkp 1012 (by simp)).trans h12,
    by rw [hkp 1261 (by simp), hkp 1260 (by simp)]; exact hF2, ?_, hjl,
    by rw [hkp 1013 (by simp), hkp 1020 (by simp)]; exact h13, (hkp 1076 (by simp)).trans h76⟩
  rw [hg', hσ]
  show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _
  rw [add_eq, h35, h62, ← BitVec.ofNat_add]

/-- **The delta next** (`c1971`): `filled`'s slot. -/
theorem step_c1971 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971
      (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1974
        (BaseB rt S σ0 m0 a c1974 (Q1974 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w1971_ok
  rw [w1971] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1971 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1971_1974 h hS hA h1 hl⟩, trivial⟩

/-- **`filled`'s slot `j + 1`** (`c1974`): the delta written. -/
theorem step_c1974 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1974
      (BaseB rt S σ0 m0 a c1974 (Q1974 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985
        (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w1974_ok
  rw [w1974] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1974 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1974_1985 h hS hA h1 hl⟩, trivial⟩

/-- **`grow_one(&filled)`** (`c2185`): `filled` grown, or a stop. -/
theorem step_c2185 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgrow : LeafBlockGrowOneSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2185
      (BaseB rt S σ0 m0 a c2185 (Q2185 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2186
      (BaseB rt S σ0 m0 a c2186 (Q2186 bks i j)) g st (rtRel σ0.own)) ∨ AtStop st) st := by
  have hw := w2185_ok
  rw [w2185] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2185 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2185_2186 h hSr hgrow hA h1 hl rfl, trivial⟩

/-- **`filled` grown** (`c2186`): the delta next. -/
theorem step_c2186 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2186
      (BaseB rt S σ0 m0 a c2186 (Q2186 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1971
        (BaseB rt S σ0 m0 a c1971 (Q1971 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2186_ok
  rw [w2186] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2186 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2186_1971 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
