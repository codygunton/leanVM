module

public import ProverAsm.Witness.X64.Glue.Announce.Step
public import ProverAsm.Commit.X64.Keep.Start

/-!
# The announce fragment's start: `AnnouncePre` is at the cut `s0`

At the fragment's start `m0` (`proveAnnounceLoc`, directive 2658) the machine is at `s0` as a function entered from
`m0` with `fsz = 8` (`ProverAsm.Runtime.Fragment`). The ghosts (`startG`): below 18 the fixed ones; 18 and 19 the
public input's and the IV's addresses; 22 to 29 the scalars; 30 to 33 the public input's words; 34 to 37 the IV's;
52 and 53 the placements' buffer and length.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64.Keep (byteOf_digit)
open ProverAsm.Transcript.X64Tier (inRange_add)

@[expose] public section

/-- **The fragment's start** (2658): RBP the `Program`; the scalars, the public input's and the IV's words, the
public input's address and the placements' buffer and length in the frame. -/
def s0 : Cut2 where
  i := 2658
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx)]
  words := inW ++ [fw 472 (.var 18), fw 1976 (.var 52), fw 1984 (.var 53)]
  aliases := [(.var Reg64.rbp.idx, 2, -184)]

section
variable [Kraken.Labels]

/-- The ghosts at the start. -/
def startG (x : Ctx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 8 j else
  if j = 18 then BitVec.ofNat 64 (x.fw0 472) else
  if j = 19 then reg x.m0 .rbp + 184#64 else
  if j < 22 then 0 else
  if j < 30 then BitVec.ofNat 64 (x.words.getD (j - 22) 0) else
  if j < 34 then (x.pi.toList.getD (j - 30) 0).toBitVec else
  if j < 38 then (x.iv.toList.getD (j - 34) 0).toBitVec else
  if j = 52 then BitVec.ofNat 64 (x.fw0 1976) else
  if j = 53 then BitVec.ofNat 64 (x.fw0 1984) else 0

/-- The facts at the start: the direction flag clear, the ghosts' meanings but `committed_size`'s, the runtime as at
the entry. -/
def PS (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ i < 8, g (22 + i) = BitVec.ofNat 64 (x.words.getD i 0)) ∧
    (∀ i (hi : i < 4), g (30 + i) = x.pi[i].toBitVec) ∧ (∀ i (hi : i < 4), g (34 + i) = x.iv[i].toBitVec) ∧
    g 18 = BitVec.ofNat 64 (x.fw0 472) ∧ g 19 = reg x.m0 .rbp + 184#64 ∧
    g 52 = BitVec.ofNat 64 (x.fw0 1976) ∧ g 53 = BitVec.ofNat 64 (x.fw0 1984) ∧ Rt0 x d

theorem getD_toList {v : Vector UInt64 4} {i : Nat} (hi : i < 4) : v.toList.getD i 0 = v[i] := by
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, Option.getD_some]

theorem startG_PS {x : Ctx} (hx : Ok x) : PS x (startG x) x.m0 := by
  refine ⟨hx.pre.1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, rfl, rfl, rfl, rfl, hx.rtB0⟩
  · simp only [startG, show ¬ 22 + i < 18 by omega, show 22 + i ≠ 18 by omega, show 22 + i ≠ 19 by omega,
      show ¬ 22 + i < 22 by omega, show 22 + i < 30 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [startG, show ¬ 30 + i < 18 by omega, show 30 + i ≠ 18 by omega, show 30 + i ≠ 19 by omega,
      show ¬ 30 + i < 22 by omega, show ¬ 30 + i < 30 by omega, show 30 + i < 34 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, getD_toList hi]
  · simp only [startG, show ¬ 34 + i < 18 by omega, show 34 + i ≠ 18 by omega, show 34 + i ≠ 19 by omega,
      show ¬ 34 + i < 22 by omega, show ¬ 34 + i < 30 by omega, show ¬ 34 + i < 34 by omega,
      show 34 + i < 38 by omega, ↓reduceIte, Nat.add_sub_cancel_left, getD_toList hi]

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The start's regions: the frame from RSP − 8, the public input, the IV. -/
theorem s0_regions (x : Ctx) : s0.regions (startG x) =
    [(fragBase x.m0, 2896), (BitVec.ofNat 64 (x.fw0 472), 48), (reg x.m0 .rbp + 184#64, 32)] := rfl

/-- The frame's word `o(%rsp)` at the start, byte by byte. -/
theorem frame_byte (hx : Ok x) {o : Nat} (ho : o + 8 ≤ 2888) {t : Nat} (ht : t < 8) :
    x.m0.dmem.get? (fragBase x.m0 + BitVec.ofNat 64 (o + 8 + t)) = some (byteOf (BitVec.ofNat 64 (x.fw0 o)) t) := by
  have hm : Mapped x.m0.dmem (frameAt x.m0 o) 8 := fun i hi ↦ by
    have := hx.ff.mapped hx.stk hx.S8 (o + 8 + i) (by omega)
    rwa [fragBase_add _ (by omega), show o + 8 + i - 8 = o + i by omega, ← addr_add] at this
  rw [fragBase_add _ (by omega), show o + 8 + t - 8 = o + t by omega, ← addr_add]
  rw [show rspOf x.m0 + BitVec.ofNat 64 o = frameAt x.m0 o from rfl, get?_of_word hm ht,
    ProverAsm.Witness.X64.Lanes.Call.word_eq hm]
  rfl

/-- A `WordAt` word's bytes. -/
theorem wordAt_byteOf {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) {t : Nat}
    (ht : t < 8) : d.get? (a + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 v) t) := by
  rw [h.byte ht, byteOf_digit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- **The fragment's start is at `s0`.** -/
theorem start_at (hx : Ok x) :
    At2 k x.m0 8 x.Out no s0 (PS x) (startG x) ⟨x.m0, Host.addrOf (k + s0.i)⟩ := by
  have hfm : Mapped x.m0.dmem (fragBase x.m0) 2896 := hx.ff.mapped hx.stk hx.S8
  have hfnw : NoWrap (fragBase x.m0) 2896 := hx.ff.noWrap
  have hpim := hx.readsMapped _ hx.pi_mem
  have hivm := hx.readsMapped _ hx.iv_mem
  have hd := hx.disj
  have hbig : ∀ r ∈ proveAnnounceLoc.reads x.m0, Apart (fragBase x.m0) 2896 r.1 r.2 := fun r hr ↦ by
    have h := Disjoint.head_apart hd r (List.mem_append_left _ hr)
    have h0 := hx.r0
    have hfb := fragBase_toNat (m := x.m0) (by have := hx.S8; simp only [Ctx.r0] at h0; omega)
    have hbt := hx.big_toNat
    unfold Apart at h ⊢
    rw [hfb]
    simp only [Ctx.r0] at *
    omega
  have hpiiv : Apart (BitVec.ofNat 64 (x.fw0 472)) 48 (reg x.m0 .rbp + 184#64) 32 := by
    have h := hd.2
    simp only [AnnounceLoc.reads, proveAnnounceLoc, List.cons_append, List.pairwise_cons] at h
    exact ProverAsm.Transcript.X64Tier.Apart.symm (h.2.1.1 _ (by simp))
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (s0.regions (startG x))[r]? = some (b, n) →
      (r = 0 ∧ b = fragBase x.m0 ∧ n = 2896) ∨ (r = 1 ∧ b = BitVec.ofNat 64 (x.fw0 472) ∧ n = 48) ∨
        (r = 2 ∧ b = reg x.m0 .rbp + 184#64 ∧ n = 32) := by
    intro r b n hr
    rw [s0_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 2, hr => cases hr; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
    | _ + 3, hr => cases hr
  have hwf : (s0.envAt k (startG x) x.m0).WFRo := by
    refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' _ hne hr hr' ↦ ?_⟩
    · rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact hfnw
      · exact hpim.2
      · exact hivm.2
    · rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact hfm i hi
      · exact hpim.1 i hi
      · exact hivm.1 i hi
    · rcases hreg r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hreg r' b' n' hr' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals first
        | exact absurd rfl hne
        | exact hbig _ hx.pi_mem
        | exact hbig _ hx.iv_mem
        | exact ProverAsm.Transcript.X64Tier.Apart.symm (hbig _ hx.pi_mem)
        | exact ProverAsm.Transcript.X64Tier.Apart.symm (hbig _ hx.iv_mem)
        | exact hpiiv
        | exact ProverAsm.Transcript.X64Tier.Apart.symm hpiiv
  have hb0 : (s0.envAt k (startG x) x.m0).base 0 = fragBase x.m0 := rfl
  have hb1 : (s0.envAt k (startG x) x.m0).base 1 = BitVec.ofNat 64 (x.fw0 472) := rfl
  have hb2 : (s0.envAt k (startG x) x.m0).base 2 = reg x.m0 .rbp + 184#64 := rfl
  have hfix : Fixed x.m0 8 (startG x) :=
    ⟨fun r ↦ by
      show (if r.idx < 18 then fixedG x.m0 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg x.m0 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  have hPS := startG_PS hx
  obtain ⟨-, hsc, hpi, hiv, -, -, -, -, -⟩ := hPS
  have hpiA := hx.piAt
  have hivA := hx.ivAt
  have hfw : ∀ o, o + 8 ≤ 2888 → ∀ {j : Nat}, startG x j = BitVec.ofNat 64 (x.fw0 o) → ∀ t < 8,
      x.m0.dmem.get? ((s0.envAt k (startG x) x.m0).base 0 + BitVec.ofNat 64 (o + 8 + t)) =
        some (byteOf ((Sym.var j).eval (s0.envAt k (startG x) x.m0)) t) := fun o ho j hj t ht ↦ by
    rw [hb0, show (Sym.var j).eval (s0.envAt k (startG x) x.m0) = startG x j from rfl, hj]
    exact frame_byte hx ho ht
  have hpw : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 48 → WordAt x.m0.dmem (BitVec.ofNat 64 (x.fw0 472) + BitVec.ofNat 64 o) 8 v →
      v < 2 ^ 64 → ∀ {s : Sym}, s.eval (s0.envAt k (startG x) x.m0) = BitVec.ofNat 64 v → ∀ t < 8,
      x.m0.dmem.get? ((s0.envAt k (startG x) x.m0).base 1 + BitVec.ofNat 64 (o + t)) =
        some (byteOf (s.eval (s0.envAt k (startG x) x.m0)) t) := fun o v _ hw hv s hs t ht ↦ by
    rw [hb1, hs, ← addr_add]
    exact wordAt_byteOf hw hv ht
  have hiw : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 32 → WordAt x.m0.dmem (reg x.m0 .rbp + 184#64 + BitVec.ofNat 64 o) 8 v →
      v < 2 ^ 64 → ∀ {s : Sym}, s.eval (s0.envAt k (startG x) x.m0) = BitVec.ofNat 64 v → ∀ t < 8,
      x.m0.dmem.get? ((s0.envAt k (startG x) x.m0).base 2 + BitVec.ofNat 64 (o + t)) =
        some (byteOf (s.eval (s0.envAt k (startG x) x.m0)) t) := fun o v _ hw hv s hs t ht ↦ by
    rw [hb2, hs, ← addr_add]
    exact wordAt_byteOf hw hv ht
  have hpiv : ∀ i (hi : i < 4), (x.pi[i].toBitVec : BitVec 64) = BitVec.ofNat 64 x.pi[i].toNat := fun i hi ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have hivv : ∀ i (hi : i < 4), (x.iv[i].toBitVec : BitVec 64) = BitVec.ofNat 64 x.iv[i].toNat := fun i hi ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have hfwo : x.fw0 472 = x.fw0 472 := rfl
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun q hq ↦ by simp [s0] at hq)
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [s0] at hq) (fun q hq ↦ by simp [s0] at hq),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO ↦ ?_, fun r hr ↦ by simp [s0] at hr, startG_PS hx⟩
  · simp only [s0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show rspOf x.m0 = (s0.envAt k (startG x) x.m0).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfix.regs .rbp).symm
  · have hlt : ∀ i, i < 8 → x.words.getD i 0 < 2 ^ 64 := fun i _ ↦ by
      simp only [Ctx.words, Ctx.fw0, frameWord, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (Ctx.scalarOffs[i]?) <;> simp [ProverAsm.Runtime.wordOf_lt]
    simp only [s0, inW, List.cons_append, List.singleton_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw
    sorry
  · simp only [s0, List.mem_singleton] at hq
    subst hq
    show startG x Reg64.rbp.idx = (s0.envAt k (startG x) x.m0).base 2 + BitVec.ofInt 64 (-184)
    rw [hb2, hfix.regs .rbp, BitVec.add_assoc]
    rfl
  · have hn : n ≤ 2896 := by
      rcases hreg r b n hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
    rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hx.mine_not_out (.inl (inRange_add _ hi)) hO
    · exact hx.out_far hO (hx.read_far hx.pi_mem hi)
    · exact hx.out_far hO (hx.read_far hx.iv_mem hi)

end

end

end ProverAsm.Witness.X64.Glue.Announce
