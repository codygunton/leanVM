module

public import ProverAsm.Bus.X64.Products.RL.CD.StepsD
public import ProverAsm.Bus.X64.Products.RL.E.Tags

/-!
# `gkr::prove_products_with`: `RL`'s part d, the chunks' loop

The chunks' `Vec` (`.LBB384_902`, 7502–7599): from `__rust_alloc`'s result (`chA`) through its first
slot (`chB`) to the loop's head (`chL`), each slot (`chW`), and the growth by `__rust_realloc` (`chG`,
`chN`) when the length reaches the capacity; out to tree 0's `coarsen` (`cc0`) or the failed growth
(`e80`, a stop: it writes the error through the word at 640, the local area's 672, then calls
`handle_error`).

A slot's cut (`chB`, `chW`) has a region of its own (26), the 16 bytes of the slot: a window in the
chunks' block that part d holds (`dChunk`), new at the edge (`fresh2_win`), its bytes the block's
(`chWin`). Each edge (`ch_edge`, by `RL.rl_fresh`) carries part d's facts (`xdAt`), the chunks'
bounds (`chInv`) by the walks' conditions and ghosts (`chLk`, `chStep`). The growth's
`__rust_realloc` (`chL_step`, by `RL.rl_rustRealloc`) leaves from the `Plain` head `chL`, its
grown capacity `mxS` at least twice the capacity and at most `2^60 - 1` (`mxS_ge`, `rovfS_eval`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith
open ProverAsm.Bus.X64.Products.RL.E (eBlocks XE glKeep glOk_at xe_carry eBlocks_carry caps_carry regs26
  rsP_ghost psA_alias)
open R BIN RL

set_option Elab.async false

@[expose] public section

/-! ## The grown capacity -/

section
variable [Kraken.Labels] {env : Env}

/-- The grown capacity is no less than twice the capacity, nor than the request. -/
theorem mxS_ge (R c : Sym) :
    ((dblS c).eval env).toNat ≤ ((mxS R c).eval env).toNat ∧
      ((reqS R c).eval env).toNat ≤ ((mxS R c).eval env).toNat := by
  simp only [mxS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  generalize (reqS R c).eval env = q
  generalize (dblS c).eval env = d
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    omega
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      not_and, Decidable.not_not] at h
    by_cases hq : q.toNat < d.toNat
    · omega
    · rw [h (by simpa using hq)]; omega

/-- Twice a capacity below `2^60`. -/
theorem dblS_toNat {c : Sym} (h : (c.eval env).toNat ≤ capMax) :
    ((dblS c).eval env).toNat = 2 * (c.eval env).toNat := by
  have h' : (c.eval env).toNat ≤ 1152921504606846975 := h
  simp only [dblS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The growth's overflow branch not taken: the grown capacity at most `2^60 - 1`. -/
theorem rovfS_eval {R c : Sym} (h : (rovfS R c).eval env = false) : ((mxS R c).eval env).toNat ≤ capMax := by
  simp only [rovfS, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits] at h
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), setWidth_replaceLow, setWidth_replaceLow] at h
  simp only [BitVec.setWidth_eq] at h
  refine Classical.byContradiction fun hx => ?_
  unfold capMax at hx
  have hc : (gtS (mxS R c) 1152921504606846975).eval env = true := by
    simp only [gtS, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨by simp only [BitVec.toNat_ofNat, Width.bits]; omega, fun he => hx (by rw [he]; decide)⟩
  rw [hc] at h
  simp only [ite_true] at h
  split at h <;> revert h <;> decide

end

/-! ## The chunks' block and the slot's window -/

/-- The chunks' block: at ghost 1320, `cap << 4` bytes (`cap` ghost 1327). -/
def chBlk (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 1320, (g 1327 <<< 4).toNat)

/-- The chunks' block of a cut of the loop with it (block not null). -/
theorem chunkB_blk {g : Nat → BitVec 64} (h0 : g 1320 ≠ 0) : chunkB (g 1327) (g 1320) = [chBlk g] := by
  unfold chunkB
  split
  · exact absurd ‹_› h0
  · rfl

/-- `b + (n + 8) - 8`. -/
theorem slot_eq (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 (n + 8) + BitVec.ofNat 64 18446744073709551608 = b + BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 from rfl, BitVec.add_zero]

/-- **The slot's window in the chunks' block** at a slot's cut (`chB`, `chW`): the block (`chBlk`)
part d holds, live and allowed, not wrapping, and the window's 16 bytes from ghost 1330 inside it. -/
theorem chWin {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d d' : DataMem} {cap : Nat → Nat} {i : Nat} (hi : i = 7502 ∨ i = 7520) (hc : chInv i g)
    (ho : Owns bk T sc (eBlocks g cap ++ dChunk i g) σ d) (hm : LiveMapped σ d') :
    chBlk g ∈ σ.live ∧ bk (chBlk g) ∧ NoWrap (chBlk g).1 (chBlk g).2 ∧
      (chBlk g).1.toNat ≤ (g 1330).toNat ∧ (g 1330).toNat + 16 ≤ (chBlk g).1.toNat + (chBlk g).2 := by
  have hd : dChunk i g = [chBlk g] ∧ 4 ≤ (g 1327).toNat ∧ (g 1327).toNat ≤ capMax := by
    rcases hi with rfl | rfl
    · exact ⟨chunkB_blk hc.1, hc.2.1, hc.2.2.1⟩
    · exact ⟨chunkB_blk hc.1, hc.2.1, hc.2.2.1⟩
  obtain ⟨hlv, hbk⟩ := ho.live _ (List.mem_append_right _ (by rw [hd.1]; exact List.mem_singleton_self _))
  have hnw : NoWrap (chBlk g).1 (chBlk g).2 := (hm _ hlv).2.1
  obtain ⟨-, hc4, hcM⟩ := hd
  have h16 : (chBlk g).2 = 16 * (g 1327).toNat := shl4_toNat hcM
  refine ⟨hlv, hbk, hnw, ?_⟩
  unfold NoWrap at hnw
  rw [h16] at hnw ⊢
  dsimp only [chBlk] at hnw ⊢
  rcases hi with rfl | rfl
  · obtain ⟨-, -, -, e⟩ := hc
    rw [e]
    omega
  · obtain ⟨-, -, -, hl, -, e⟩ := hc
    rw [e, toNat_add_ofNat _ _ (by omega)]
    omega

/-! ## The chunks' cuts -/

/-- A slot's cut: `chB k` or `chW k`. -/
def ChW (A : Cut2) : Prop := ∃ k, A = chB k ∨ A = chW k

theorem chB_std (k : Nat) : Std (chB k) := ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩
theorem chW_std (k : Nat) : Std (chW k) := ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩

theorem ChW.std {A : Cut2} (h : ChW A) : Std A := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact chB_std k
  · exact chW_std k

theorem ChW.rs {A : Cut2} (h : ChW A) : A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(1330, 16)] := by
  obtain ⟨k, rfl | rfl⟩ := h <;> rfl

theorem ChW.born {A : Cut2} (h : ChW A) : A.born = [8, 9, 26] := by
  obtain ⟨k, rfl | rfl⟩ := h <;> rfl

theorem ChW.i {A : Cut2} (h : ChW A) : A.i = 7502 ∨ A.i = 7520 := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact .inl rfl
  · exact .inr rfl

theorem ChW.bounds {A : Cut2} (h : ChW A) : A.bounds.drop 17 = [] := by
  obtain ⟨k, rfl | rfl⟩ := h <;> simp [chB, chW, cutL, cutB, cut3, cut2, alignB, constAl, consts_length]

/-- A chunks' cut: `Plain`, or a slot's. -/
abbrev ChC (A : Cut2) : Prop := Plain A ∨ ChW A

theorem ChC.std {A : Cut2} (h : ChC A) : Std A := h.elim Plain.std ChW.std

theorem ChC.rs {A : Cut2} (h : ChC A) : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t :=
  h.elim (fun hp => ⟨[], by rw [hp.rs, List.append_nil]⟩) fun hw => ⟨_, hw.rs⟩

theorem ChC.bounds {A : Cut2} (h : ChC A) : A.bounds.drop 17 = [] := h.elim Plain.bounds_drop ChW.bounds

/-- A cut of `RL.cutL`'s with no region of its own born. -/
theorem cutL_born {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {t : Sym} :
    (cutL i regs words (task := t)).born = [8, 9] := rfl

/-! ## The chunks' bounds along an edge -/

/-- The edges of the chunks' loop by directive (`chSpec`'s). -/
def chPairs : List (Nat × Nat) := [(7500, 7502), (7502, 7526), (7526, 7520), (7520, 7526), (7597, 7509), (7509, 7520)]

/-- **The chunks' loop's measure** at part d's cut `i`: four times the slots left (`capMax + 1` less
the length at the head `chL`, one fewer from a slot's cut on: `chW`, `chN`, `chG`), plus the cut's
rank (`chL` 0, `chW` 1, `chN` 2, `chG` 3); `chA` and `chB` above the loop, its exits `0`. Each edge
of the loop lowers it (`chStep`, `chL_step`). -/
def chMu (i : Nat) (g : Nat → BitVec 64) : Nat :=
  match i with
  | 7500 => 4 * capMax + 6
  | 7502 => 4 * capMax + 5
  | 7526 => 4 * (capMax + 1 - (g 1325).toNat)
  | 7520 => 4 * (capMax - (g 1325).toNat) + 1
  | 7509 => 4 * (capMax - (g 1325).toNat) + 2
  | 7597 => 4 * (capMax - (g 1325).toNat) + 3
  | _ => 0

section
variable [Host]

/-- **The chunks' bounds and block along an edge** of `chPairs` from `i` to `j`: from `i`'s bounds at
the ghosts `env.vars`, the edge's conditions (`chSpec`'s) and the ghosts `g'` it sets, `j`'s, the
chunks' block the same, the measure lower. -/
theorem chStep {i j : Nat} {env : Env} {g' : Nat → BitVec 64} (hij : (i, j) ∈ chPairs)
    (hc : ∀ c ∈ (chSpec i j).1, c.1.eval env = c.2) (hs : ∀ q ∈ (chSpec i j).2, g' q.1 = q.2.eval env)
    (hinv : chInv i env.vars) :
    chInv j g' ∧ dChunk j g' = dChunk i env.vars ∧ chMu j g' < chMu i env.vars := by
  simp only [chPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · /- `chA → chB`: the block not null, the window its first slot -/
    have e30 : g' 1330 = env.vars 1320 := hs (1330, v 1320) (by decide)
    have e20 : g' 1320 = env.vars 1320 := hs (1320, v 1320) (by decide)
    have e27 : g' 1327 = env.vars 1327 := hs (1327, v 1327) (by decide)
    have h0 := nzC_ne (hc (nzC 1320, false) (by decide))
    obtain ⟨h4, hM⟩ := hinv
    refine ⟨⟨by rw [e20]; exact h0, by rw [e27]; exact h4, by rw [e27]; exact hM, by rw [e30, e20]⟩, ?_,
      show 4 * capMax + 5 < 4 * capMax + 6 by omega⟩
    show chunkB (g' 1327) (g' 1320) = chunkB (env.vars 1327) (env.vars 1320)
    rw [e27, e20]
  · /- `chB → chL`: the first slot written -/
    have e25 : g' 1325 = BitVec.ofNat 64 1 := hs (1325, .lit 1) (by decide)
    have e26 : g' 1326 = BitVec.ofNat 64 24 := hs (1326, .lit 24) (by decide)
    have e20 : g' 1320 = env.vars 1320 := hs (1320, v 1320) (by decide)
    have e27 : g' 1327 = env.vars 1327 := hs (1327, v 1327) (by decide)
    obtain ⟨h0, h4, hM, -⟩ := hinv
    have h1 : (g' 1325).toNat = 1 := by rw [e25]; rfl
    refine ⟨⟨by rw [e20]; exact h0, by rw [e27]; exact h4, by rw [e27]; exact hM, by rw [h1, e27]; omega,
      by rw [e26, h1]⟩, ?_, show 4 * (capMax + 1 - (g' 1325).toNat) < 4 * capMax + 5 by omega⟩
    show chunkB (g' 1327) (g' 1320) = chunkB (env.vars 1327) (env.vars 1320)
    rw [e27, e20]
  · /- `chL → chW`: the length below the capacity -/
    have e30 : g' 1330 = (slotS (v 1320)).eval env := hs (1330, slotS (v 1320)) (by decide)
    have e20 : g' 1320 = env.vars 1320 := hs (1320, v 1320) (by decide)
    have e25 : g' 1325 = env.vars 1325 := hs (1325, v 1325) (by decide)
    have e26 : g' 1326 = env.vars 1326 := hs (1326, v 1326) (by decide)
    have e27 : g' 1327 = env.vars 1327 := hs (1327, v 1327) (by decide)
    have hne := hc (.not (.cmp .eq .W64 (v 1325) (v 1327)), true) (by decide)
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, v, Bool.not_eq_true', beq_eq_false_iff_ne] at hne
    obtain ⟨h0, h4, hM, hl, h26⟩ := hinv
    have hl' : (env.vars 1325).toNat < (env.vars 1327).toNat :=
      lt_of_le_of_ne hl fun h => hne (BitVec.eq_of_toNat_eq h)
    refine ⟨⟨by rw [e20]; exact h0, by rw [e27]; exact h4, by rw [e27]; exact hM, by rw [e25, e27]; exact hl',
      by rw [e26, e25]; exact h26, ?_⟩, ?_, ?_⟩
    · rw [e30, e20, e25]
      simp only [slotS, Sym.eval, BinOp.apply, low_W64, ext_W64, v]
      rw [h26, slot_eq]
    · show chunkB (g' 1327) (g' 1320) = chunkB (env.vars 1327) (env.vars 1320)
      rw [e27, e20]
    · show 4 * (capMax - (g' 1325).toNat) + 1 < 4 * (capMax + 1 - (env.vars 1325).toNat)
      rw [e25]
      omega
  · /- `chW → chL`: the next slot -/
    have e25 : g' 1325 = env.vars 1325 + BitVec.ofNat 64 1 := by
      rw [hs (1325, .bin .add .W64 (v 1325) (.lit 1)) (by decide)]
      simp [Sym.eval, BinOp.apply, v]
    have e26 : g' 1326 = BitVec.ofNat 64 16 + env.vars 1326 := by
      rw [hs (1326, .bin .add .W64 (.lit 16) (v 1326)) (by decide)]
      simp [Sym.eval, BinOp.apply, v]
    have e20 : g' 1320 = env.vars 1320 := hs (1320, v 1320) (by decide)
    have e27 : g' 1327 = env.vars 1327 := hs (1327, v 1327) (by decide)
    obtain ⟨h0, h4, hM, hl, h26, -⟩ := hinv
    have h1 : (g' 1325).toNat = (env.vars 1325).toNat + 1 := by
      rw [e25, toNat_add_ofNat _ _ (by omega)]
    refine ⟨⟨by rw [e20]; exact h0, by rw [e27]; exact h4, by rw [e27]; exact hM, by rw [h1, e27]; omega, ?_⟩, ?_,
      show 4 * (capMax + 1 - (g' 1325).toNat) < 4 * (capMax - (env.vars 1325).toNat) + 1 by omega⟩
    · rw [e26, h26, h1, ← BitVec.ofNat_add]
      congr 1
      omega
    · show chunkB (g' 1327) (g' 1320) = chunkB (env.vars 1327) (env.vars 1320)
      rw [e27, e20]
  · /- `chG → chN`: the grown block not null -/
    have e25 : g' 1325 = env.vars 1325 := hs (1325, v 1325) (by decide)
    have e26 : g' 1326 = env.vars 1326 := hs (1326, v 1326) (by decide)
    have e28 : g' 1328 = env.vars 1328 := hs (1328, v 1328) (by decide)
    have e29 : g' 1329 = env.vars 1329 := hs (1329, v 1329) (by decide)
    have hnz := hc (.not (nzC 1328), true) (by decide)
    simp only [SBool.eval, Bool.not_eq_true'] at hnz
    have h0 := nzC_ne hnz
    obtain ⟨h4, hM, hl, h26⟩ := hinv h0
    refine ⟨⟨by rw [e28]; exact h0, by rw [e29]; exact h4, by rw [e29]; exact hM, by rw [e25, e29]; exact hl,
      by rw [e26, e25]; exact h26⟩, ?_,
      show 4 * (capMax - (g' 1325).toNat) + 2 < 4 * (capMax - (env.vars 1325).toNat) + 3 by rw [e25]; omega⟩
    show chunkB (g' 1329) (g' 1328) = chunkB (env.vars 1329) (env.vars 1328)
    rw [e29, e28]
  · /- `chN → chW`: the slot in the grown block -/
    have e30 : g' 1330 = (slotS (v 1328)).eval env := hs (1330, slotS (v 1328)) (by decide)
    have e20 : g' 1320 = env.vars 1328 := hs (1320, v 1328) (by decide)
    have e27 : g' 1327 = env.vars 1329 := hs (1327, v 1329) (by decide)
    have e25 : g' 1325 = env.vars 1325 := hs (1325, v 1325) (by decide)
    have e26 : g' 1326 = env.vars 1326 := hs (1326, v 1326) (by decide)
    obtain ⟨h0, h4, hM, hl, h26⟩ := hinv
    refine ⟨⟨by rw [e20]; exact h0, by rw [e27]; exact h4, by rw [e27]; exact hM, by rw [e25, e27]; exact hl,
      by rw [e26, e25]; exact h26, ?_⟩, ?_,
      show 4 * (capMax - (g' 1325).toNat) + 1 < 4 * (capMax - (env.vars 1325).toNat) + 2 by rw [e25]; omega⟩
    · rw [e30, e20, e25]
      simp only [slotS, Sym.eval, BinOp.apply, low_W64, ext_W64, v]
      rw [h26, slot_eq]
    · show chunkB (g' 1327) (g' 1320) = chunkB (env.vars 1329) (env.vars 1328)
      rw [e27, e20]

end

/-! ## An edge of the chunks' loop -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At a cut `i` of part d: `Base` and `PR` with part d's facts there (`xdAt`). -/
abbrev PD (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (xdAt T sc (Blk σ0 m0 T pool wp cell sc a) i) g d

/-- **The next cuts of a step of the chunks' loop** from measure `n`: at a cut of `Bs` with part d's
facts and a lower measure (`chMu`), or at a stop. -/
abbrev XNextL (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (n : Nat) (Bs : List Cut2) (s : MachineState) : Prop :=
  (∃ B ∈ Bs, ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
    (PD rt σ0 m0 T pool wp cell dtpoff sc a B.i) g s ∧ chMu B.i g < n) ∨ AtStop s

/-- Part d's facts and `c` of the ghosts: part d's facts, and `c`. -/
theorem pd_split {B : Cut2} {c : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (h : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (fun σ g d => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i σ g d ∧ c g) g d) g s) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (PD rt σ0 m0 T pool wp cell dtpoff sc a B.i) g s ∧
      c g := by
  obtain ⟨σ, h1, h2, h3, hx, hc⟩ := h.p.2.rt
  exact ⟨{ h with p := ⟨h.p.1, { h.p.2 with rt := ⟨σ, h1, h2, h3, hx⟩ }⟩ }, hc⟩

/-- The chunks' bounds at a cut of part d with its facts. -/
theorem pd_chInv {A : Cut2} {g : Nat → BitVec 64} {s : MachineState}
    (h : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g s) :
    chInv A.i g :=
  let ⟨_, _, _, _, hx⟩ := h.p.2.rt
  hx.2.2.2.2

/-- A byte of a chunks' cut's region 26 below its size: in the slot's window, so in the chunks'
block (`chWin`). A `Plain` cut has no region 26. -/
theorem chWinA {A : Cut2} (hAc : ChC A) {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} {d' : DataMem} (hx : xdAt T sc bk A.i σ g d) (hm : LiveMapped σ d')
    {q : Nat × Nat × Nat} (hq1 : q.1 = 26) (hq : q.2.2 ≤ sizeAt A.toCut 26) {x : BitVec 64}
    (hxq : InLim (A.envAt k g d) [q] x) :
    chBlk g ∈ σ.live ∧ bk (chBlk g) ∧ InRange (chBlk g).1 (chBlk g).2 x := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hxq
  rw [List.mem_singleton] at hq'
  subst hq'
  have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
  rw [hq1, Cut.regions_get] at hb'
  rcases hAc with hAp | hAw
  · rw [List.getElem?_eq_none (by rw [hAp.length])] at hb'
    cases hb'
  have hr : A.rs[26]? = some (1330, 16) := by rw [hAw.rs]; rfl
  rw [hr] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have e : sizeAt A.toCut 26 = 16 := by
    unfold sizeAt; rw [show A.toCut.rs = A.rs from rfl, hr]; rfl
  rw [e] at hq
  obtain ⟨⟨cap, -, ho⟩, -, -, -, hc⟩ := hx
  obtain ⟨hlv, hbk, hnw, hlo, hhi⟩ := chWin hAw.i hc ho hm
  exact ⟨hlv, hbk, (inRange_iff hnw).mpr (by omega)⟩

/-- The slot's alias at a slot's cut: `chB`'s at the block, `chW`'s at the block plus the slot's
offset plus 8. -/
theorem ChW.alias {B : Cut2} (hBw : ChW B) {g : Nat → BitVec 64} (hc : chInv B.i g) (d : MachineData) :
    ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have e : (B.envAt k g d).regions[26]? = some (g 1330, 16) := by
    show (B.regions g)[26]? = _
    rw [Cut.regions_get, hBw.rs]; rfl
  obtain ⟨kk, rfl | rfl⟩ := hBw
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact psA_alias ⟨_, rfl⟩ _ _ q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, -, h30⟩ := hc
      simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      exact h30.symm
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact psA_alias ⟨_, rfl⟩ _ _ q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, -, -, h26, h30⟩ := hc
      simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BinOp.apply, low_W64,
        ext_W64]
      show g 1320 + g 1326 = g 1330 + BitVec.ofInt 64 8
      rw [h30, h26, BitVec.ofNat_add, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc]

/-- **An edge of the chunks' loop** (`chEdge`) between chunks' cuts: `RL.rl_fresh` with the writes in
the slot's window, in the chunks' block (`chWinA`), `B`'s window new in the block (`fresh2_win`, by
`chWin`), part d's facts carried, the chunks' bounds and block at `B` given (`hinv`, `hdc`). -/
theorem ch_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAc : ChC A) (hBc : ChC B) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r) (hBi : B.i ≠ 7628)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (he : chEdge A B Sy = true)
    (hinv : chInv A.i g → chInv B.i (gOf (σOf [] A B Sy) (A.envAt k g st.data)))
    (hdc : chInv A.i g → dChunk B.i (gOf (σOf [] A B Sy) (A.envAt k g st.data)) = dChunk A.i g) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (PD rt σ0 m0 T pool wp cell dtpoff sc a B.i)
      (gOf (σOf [] A B Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨hok, hkeys, hrl, hcd, hL, hlim, hsz⟩ := chEdge_parts he
  have hrlg : ∀ j, rlKeep j = true → gOf (σOf [] A B Sy) (A.envAt k g st.data) j = g j :=
    fun j hj => gOf_keep (hrl j hj)
  have hcdg : ∀ j, cdKeep j = true → gOf (σOf [] A B Sy) (A.envAt k g st.data) j = g j :=
    fun j hj => gOf_keep (hcd j hj)
  have hglg : ∀ j, glKeep j = true → gOf (σOf [] A B Sy) (A.envAt k g st.data) j = g j :=
    fun j hj => hcdg j (cdKeep_gl hj)
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  have hcB := hinv hx1.2.2.2.2
  have hdB := hdc hx1.2.2.2.2
  have hBrs := hBc.rs
  /- a write of region 26: in the chunks' block -/
  have hw : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data →
      xdAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g st.data →
      ∀ q ∈ A.dirty.tail ++ limOf Sy, q.1 = 26 → ∀ x, InLim (A.envAt k g st.data) [q] x →
        chBlk g ∈ σr.live ∧ Blk σ0 m0 T pool wp cell sc a (chBlk g) ∧ InRange (chBlk g).1 (chBlk g).2 x :=
    fun σr hrt hx q hq hq1 x hxq => chWinA hAc hx hrt.2.1.1.2.2 hq1 (hsz q hq hq1) hxq
  have hhs : ∀ q : Nat × Nat × Nat, q.1 ∈ chHs A.i → q.1 = 26 := fun q hq => by
    unfold chHs at hq
    split at hq
    · exact List.mem_singleton.mp hq
    · exact absurd hq List.not_mem_nil
  refine rl_fresh hpre hS hAc.std hBc.std hA hm hpc hok hkeys hL (fun σr hrt hx q hq hst x hxq => ?_)
    (fun j hj => hrl j (rlKeep_PRG hj)) (fun q hq hs x hxq => ?_) ?_ ?_
    (fun q hq => by rw [hBc.bounds] at hq; cases hq) (fun σr _ hx hc => ?_)
  · /- the writes: the chunks' block -/
    have hq1 : q.1 = 26 := (hlim q hq).resolve_left (by rw [hst]; decide)
    obtain ⟨hlv, hbk, hin⟩ := hw σr hrt hx q (List.mem_append_right _ hq) hq1 x hxq
    exact .inr ⟨⟨_, hlv, hin⟩, (hbk.1 x hin).1⟩
  · /- the window's bytes: the heap part -/
    obtain ⟨-, hbk, hin⟩ := hw σ1 hrt1 hx1 q hq (hhs q hs) x hxq
    exact hbk.hp hin g
  · /- `B`'s window new -/
    rcases hBc with hBp | hBw
    · exact fresh2_none (by rw [hBp.length])
    obtain ⟨⟨cap, -, ho⟩, -⟩ := hx1
    rw [← eBlocks_carry hrlg hglg (cap := cap), ← hdB] at ho
    obtain ⟨hlv, hbk, hnw, hlo, hhi⟩ := chWin hBw.i hcB ho hrt1.2.1.1.2.2
    exact fresh2_win hpre hS hAc.std hAc.rs hAb hA h41 hBw.rs (by rw [hBw.born]; decide)
      (regs26 hAc.rs hBrs fun p hp => (rsP_ghost hp).elim
        (fun h => gOf_base hkeys h) fun h => by rw [h]; exact hrlg 41 (by decide))
      hbk (fun i hi => hk1 _ ((hrt1.2.1.1.2.2 _ hlv).1 i hi)) hnw (by decide) ⟨hlo, hhi⟩
  · /- `B`'s aliases -/
    rcases hBc with hBp | hBw
    · exact hBp.alias _ _
    · exact hBw.alias hcB _
  · /- part d's facts at `B` -/
    obtain ⟨⟨cap, hcp, ho⟩, hds, hrf, -, hch⟩ := hx
    refine ⟨⟨cap, caps_carry hglg hcp, ?_⟩, hds.carry hrlg (fun j hj => hcdg j (cdKeep_d hj)),
      RunsFit.carryR hrf hrlg, fun h => absurd h hBi, hinv hch⟩
    rw [eBlocks_carry hrlg hglg, hdc hch]
    exact ho.keep (CellsKept.of_pool hc) fun _ h => h

/-- The chunks' bounds and block at an edge's target from its source's, the measure lower, by `chLk`
and the leaf's conditions. -/
theorem chStep_leaf {A B : Cut2} {Bs : List Cut2} {lv : List Leaf} (hlk : chLk A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) (hB : B ∈ Bs) (hs : l.stop = .at B.i) (hij : (A.i, B.i) ∈ chPairs)
    {g : Nat → BitVec 64} {d : MachineData} (hc : CondsOk (A.envAt k g d) l.conds) :
    (chInv A.i g → chInv B.i (gOf (σOf [] A B l.S) (A.envAt k g d))) ∧
      (chInv A.i g → dChunk B.i (gOf (σOf [] A B l.S) (A.envAt k g d)) = dChunk A.i g) ∧
      (chInv A.i g → chMu B.i (gOf (σOf [] A B l.S) (A.envAt k g d)) < chMu A.i g) := by
  obtain ⟨hcs, hls⟩ := chLk_leaf hlk hl hB hs
  have h := fun hinv => chStep (env := A.envAt k g d) (g' := gOf (σOf [] A B l.S) (A.envAt k g d)) hij
    (fun c hc' => mem_of_allOf hc (hcs c hc')) (fun q hq => by unfold gOf; rw [hls q hq]) hinv
  exact ⟨fun hinv => (h hinv).1, fun hinv => (h hinv).2.1, fun hinv => (h hinv).2.2⟩

/-! ## The walks -/

/-- **A walk from a slot's cut** (`chOk`): each leaf at a cut of `Bs` (a chunks' cut, the edge in
`chPairs`) by `ch_edge`, the measure lower. -/
theorem ch_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAw : ChW A) {Bs : List Cut2} (hBs : ∀ B ∈ Bs, ChC B ∧ B.i ≠ 7628 ∧ (A.i, B.i) ∈ chPairs)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : chOk A Bs (some lv) = true) (hlk : chLk A Bs (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu A.i g) Bs) st := by
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hc, hpc⟩ => ?_)
  · obtain ⟨B, -, hst, -⟩ := chOk_leaf hok hlf
    rw [hst]; trivial
  · obtain ⟨B, hB, hst, he⟩ := chOk_leaf hok hlf
    rw [hst] at hpc
    obtain ⟨hBc, hBi, hij⟩ := hBs B hB
    obtain ⟨hinv, hdc, hmu⟩ := chStep_leaf hlk hlf hB hst hij hc
    exact .done _ (.inl ⟨B, hB, _, ch_edge hpre hS (.inr hAw) hBc
      (by rw [hAw.born]; decide) hBi hA hm hpc he hinv hdc, hmu (pd_chInv hA)⟩)

/-- A leaf of a walk from a `Plain` chunks' cut at a slot's cut of `Bs` (`chOut`): at it with part d's
facts (`ch_edge`), the measure lower. -/
theorem ch_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAp : Plain A) (hAb : A.born = [8, 9]) {Bs : List Cut2}
    (hBs : ∀ B ∈ Bs, ChC B ∧ B.i ≠ 7628 ∧ (A.i, B.i) ∈ chPairs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {lv : List Leaf} (hco : chOut A Bs (some lv) = true) (hlk : chLk A Bs (some lv) = true) {lf : Leaf}
    (hlf : lf ∈ lv) {n : Nat} (hn : Bs.any (·.i == n) = true) (hst : lf.stop = .at n) {st' : MachineState}
    (hh : lf.Holds (A.envAt k g st.data) k st') :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu A.i g) Bs) st' := by
  obtain ⟨hm, hc, hpc⟩ := hh
  obtain ⟨B, hB, hi, he⟩ := chOut_leaf hco hlf hn hst
  rw [hst, ← hi] at hpc
  obtain ⟨hBc, hBi, hij⟩ := hBs B hB
  obtain ⟨hinv, hdc, hmu⟩ := chStep_leaf hlk hlf hB (by rw [hst, hi]) hij hc
  exact .done _ (.inl ⟨B, hB, _, ch_edge hpre hS (.inl hAp) hBc
    (by rw [hAb]; decide) hBi hA hm hpc he hinv hdc, hmu (pd_chInv hA)⟩)

omit [Host] in
/-- The slots' cuts `chW k'` of the loop's head's walk. -/
theorem chW_tgts (ks : List Nat) : ∀ B ∈ ks.map chW, ChC B ∧ B.i ≠ 7628 ∧ (7526, B.i) ∈ chPairs := by
  intro B hB
  obtain ⟨k', -, rfl⟩ := List.mem_map.mp hB
  exact ⟨.inr ⟨k', .inr rfl⟩, by show (7520 : Nat) ≠ 7628; decide, by show ((7526 : Nat), (7520 : Nat)) ∈ chPairs; decide⟩

/-- **From `chA k`**: the block not null, at the first slot's cut `chB k` (`ch_out`), or a panic. -/
theorem chA_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chA kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chA kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chA kk).i (chA kk).S = some lv)
    (hok : walkR (chA kk) [] [] cdCallee [7502] cdPanics (some lv) = true)
    (hco : chOut (chA kk) [chB kk] (some lv) = true) (hlk : chLk (chA kk) [chB kk] (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chA kk).i g) [chB kk]) st :=
  rl_walkR hp hpre hS (chA_plain kk) (Bs := []) (fun _ h => absurd h List.not_mem_nil) hA hw hok cdPanics_sites
    (X' := fun _ _ _ _ => True) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ h => .inr h)
    (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    fun _ hlf n hn hst _ hh => ch_out hpre hS (chA_plain kk) rfl
      (fun B hB => by
        rw [List.mem_singleton.mp hB]
        exact ⟨.inr ⟨kk, .inl rfl⟩, by show (7502 : Nat) ≠ 7628; decide,
          by show ((7500 : Nat), (7502 : Nat)) ∈ chPairs; decide⟩)
      hA hco hlk hlf (by rw [List.mem_singleton.mp hn]; rfl) hst hh

/-- **From `chB k`**: the first slot written, at the loop's head `chL k`. -/
theorem chB_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chB kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chB kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chB kk).i (chB kk).S = some lv)
    (hok : chOk (chB kk) [chL kk] (some lv) = true) (hlk : chLk (chB kk) [chL kk] (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chB kk).i g) [chL kk]) st :=
  ch_walk hp hpre hS ⟨kk, .inl rfl⟩ (fun B hB => by
      rw [List.mem_singleton.mp hB]
      exact ⟨.inl (chL_plain kk), by show (7526 : Nat) ≠ 7628; decide,
        by show ((7502 : Nat), (7526 : Nat)) ∈ chPairs; decide⟩) hA hw hok hlk

/-- **From `chW k`**: the slot written, at the loop's head `chL k`. -/
theorem chW_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chW kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chW kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chW kk).i (chW kk).S = some lv)
    (hok : chOk (chW kk) [chL kk] (some lv) = true) (hlk : chLk (chW kk) [chL kk] (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chW kk).i g) [chL kk]) st :=
  ch_walk hp hpre hS ⟨kk, .inr rfl⟩ (fun B hB => by
      rw [List.mem_singleton.mp hB]
      exact ⟨.inl (chL_plain kk), by show (7526 : Nat) ≠ 7628; decide,
        by show ((7520 : Nat), (7526 : Nat)) ∈ chPairs; decide⟩) hA hw hok hlk

/-- **From `chN k`**: the next slot in the grown block, at `chW k` (`ch_out`). -/
theorem chN_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chN kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chN kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chN kk).i (chN kk).S = some lv)
    (hok : walkR (chN kk) [] [] cdCallee [7520] cdPanics (some lv) = true)
    (hco : chOut (chN kk) [chW kk] (some lv) = true) (hlk : chLk (chN kk) [chW kk] (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chN kk).i g) [chW kk]) st :=
  rl_walkR hp hpre hS (chN_plain kk) (Bs := []) (fun _ h => absurd h List.not_mem_nil) hA hw hok cdPanics_sites
    (X' := fun _ _ _ _ => True) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ h => .inr h)
    (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    fun _ hlf n hn hst _ hh => ch_out hpre hS (chN_plain kk) rfl
      (fun B hB => by
        rw [List.mem_singleton.mp hB]
        exact ⟨.inr ⟨kk, .inr rfl⟩, by show (7520 : Nat) ≠ 7628; decide,
          by show ((7509 : Nat), (7520 : Nat)) ∈ chPairs; decide⟩)
      hA hco hlk hlf (by rw [List.mem_singleton.mp hn]; rfl) hst hh

/-- **From `chG k`**: the grown block not null, at `chN k`, or a panic. -/
theorem chG_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chG kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chG kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chG kk).i (chG kk).S = some lv)
    (hok : walkR (chG kk) [chN kk] [] cdCallee [] cdPanics (some lv) = true)
    (hlk : chLk (chG kk) [chN kk] (some lv) = true)
    (hgl : E.glOk cdKeep (chG kk) [chN kk] [] (fun _ => {}) (some lv) = true) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chG kk).i g) [chN kk]) st :=
  rl_walkR hp hpre hS (chG_plain kk) (fun B hB => by rw [List.mem_singleton.mp hB]; exact chN_plain kk) hA hw hok
    cdPanics_sites
    (X' := fun B σ g' d => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i σ g' d ∧ chMu B.i g' < chMu (chG kk).i g)
    (fun lf hlf B hB hst hc σr d' _ hg _ hcl hx => by
      obtain rfl := List.mem_singleton.mp hB
      have hk : ∀ j, cdKeep j = true → gOf (σOf [] (chG kk) (chN kk) lf.S) ((chG kk).envAt k g st.data) j = g j :=
        fun j hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj)
      obtain ⟨hinv, hdc, hmu⟩ := chStep_leaf hlk hlf (List.mem_singleton_self _) hst
        (by show ((7597 : Nat), (7509 : Nat)) ∈ chPairs; decide) hc
      obtain ⟨⟨cap, hcp, ho⟩, hds, hrf, -, hch⟩ := hx
      refine ⟨⟨⟨cap, caps_carry (fun j hj => hk j (cdKeep_gl hj)) hcp, ?_⟩, hds.carry hg (fun j hj => hk j (cdKeep_d hj)),
        RunsFit.carryR hrf hg, fun h => absurd h (by show (7509 : Nat) ≠ 7628; decide), hinv hch⟩, hmu hch⟩
      rw [eBlocks_carry hg (fun j hj => hk j (cdKeep_gl hj)), hdc hch]
      exact ho.keep hcl fun _ h => h)
    (fun _ _ h => .inr h) (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', pd_split h⟩))
    (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)

/-- **The chunks' failed growth** (`e80`): it writes the error through the word at 640 (the local
area's 672) and calls `handle_error`, a stop. -/
theorem e80_stop (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) e80
      (PD rt σ0 m0 T pool wp cell dtpoff sc a e80.i) g st) :
    Eventually (step1 Host.exe) AtStop st :=
  (cd_to hp hpre hS e80_plain (Bs := []) (fun _ h => absurd h List.not_mem_nil) hA we80 (we80 ▸ oke80)
    (X' := fun _ _ _ => True) fun _ _ _ _ _ _ => trivial).mono
    fun _ h => h.resolve_left fun ⟨_, hB, _⟩ => absurd hB List.not_mem_nil

/-- **From the loop's head `chL k`** (`.LBB384_902`): the length below the capacity, at a slot's cut
`chW k'` (`ch_out`); all trees' chunks done, at tree 0's `coarsen` (`cc0`, its runs its descriptor's:
`ccOk`) or, the chunks' bytes overflowing, at the failed growth `e80`; else the growth's
`__rust_realloc(block, cap << 4, 8, mxS << 4)` (`rl_rustRealloc`: the length the capacity, the grown
capacity `mxS` at least twice it and at most `2^60 - 1`, `reallocSz`), at `chG k'` holding the grown
block on success; or a panic. -/
theorem chL_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hral : RustReallocSpec rt Sr) {kk : Nat}
    {ws gs : List Cut2} (hws : ∀ B ∈ ws, ChC B ∧ B.i ≠ 7628 ∧ (7526, B.i) ∈ chPairs)
    (hws0 : ws.any (·.i == 7520) = true) (hgs : ∀ C ∈ gs, Plain C ∧ C.i = 7597)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chL kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chL kk).i) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD (chL kk).i (chL kk).S = some lv)
    (hok : walkR (chL kk) [cc0, e80] gs cdCallee [7520] cdPanics (some lv) = true)
    (hco : chOut (chL kk) ws (some lv) = true) (hlk : chLk (chL kk) ws (some lv) = true)
    (hgl : E.glOk cdKeep (chL kk) [cc0, e80] [] (fun _ => {}) (some lv) = true)
    (hcc : ccOk (chL kk) (some lv) = true)
    (hdc : dCallOk (chL kk) gs cdCallee rustReallocLabel
      [(.rdi, .var 1320), (.rsi, .bin .shl .W64 (.var 1327) (.lit 4)), (.rdx, .lit 8)] reallocSz (some lv) = true) :
    Eventually (step1 Host.exe)
      (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chL kk).i g) ([cc0, e80] ++ ws ++ gs)) st := by
  have hBs : ∀ B ∈ [cc0, e80], Plain B := fun B hB => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact cc0_plain
    · exact e80_plain
  /- the length within the capacity, at most `capMax` -/
  obtain ⟨-, -, hM0, hl0, -⟩ : chInv 7526 g := pd_chInv hA
  have hmu0 : 0 < chMu (chL kk).i g := show 0 < 4 * (capMax + 1 - (g 1325).toNat) by omega
  refine rl_walkR hp hpre hS (chL_plain kk) hBs hA hw hok cdPanics_sites
    (X' := fun B σ g' d => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i σ g' d ∧ chMu B.i g' < chMu (chL kk).i g)
    (fun lf hlf B hB hst _ σr d' _ hg _ hcl hx => ?_) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, List.mem_append_left _ (List.mem_append_left _ hB), g', pd_split h⟩)) ?_
    (fun lf hlf n hn hst st' hh => (ch_out hpre hS (chL_plain kk) rfl hws hA hco hlk hlf
      (by rw [List.mem_singleton.mp hn]; exact hws0) hst hh).mono fun _ h =>
        h.imp_left fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_left _ (List.mem_append_right _ hB), h⟩)
  · /- at `cc0` or `e80`: no chunks' block -/
    have hk : ∀ j, cdKeep j = true → gOf (σOf [] (chL kk) B lf.S) ((chL kk).envAt k g st.data) j = g j :=
      fun j hj => gOf_keep (glOk_at hgl hlf hB hst hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · have h16 := ccOk_at hcc hlf hst (g := g) (d := st.data) (k := k)
      exact ⟨xdAt_of_XE (xe_carry hg (fun j hj => hk j (cdKeep_gl hj)) hcl (fun _ h => h) (XE_of_xdAt hx)) rfl
        (hx.2.1.carry hg fun j hj => hk j (cdKeep_d hj)) (RunsFit.carryR hx.2.2.1 hg)
        (fun _ => ⟨h16.1.trans (hk 1203 (by decide)).symm, h16.2.trans (hk 1204 (by decide)).symm⟩) trivial, hmu0⟩
    · exact ⟨xdAt_of_XE (xe_carry hg (fun j hj => hk j (cdKeep_gl hj)) hcl (fun _ h => h) (XE_of_xdAt hx)) rfl
        (hx.2.1.carry hg fun j hj => hk j (cdKeep_d hj)) (RunsFit.carryR hx.2.2.1 hg)
        (fun h => absurd h (by show (8898 : Nat) ≠ 7628; decide)) trivial, hmu0⟩
  /- the growth's `__rust_realloc` -/
  intro lf hlf lb C hC hs he st1 ⟨hm, hcd, hpc⟩
  obtain ⟨hCp, hCi⟩ := hgs C hC
  rw [hs] at hpc
  have hcal : cdCallee C = { res := [(.rax, 1328)] } := by unfold cdCallee; rw [hCi]; rfl
  obtain ⟨hlb, hkeys, hres, hp26, hkr, hkg, hexr, hexg, hlim, hrsp, hregs, hsz⟩ := dCallOk_leaf hdc hlf hC hs he
  rw [hcal] at hkeys hres hp26 hkr hkg hexr hexg hlim hsz he
  have hok' : callOk2 (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] [] (chL kk) C
      (pOf (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) (exOf [(.rax, 1328)] []) (chL kk) C) lf.S
      (limOf lf.S) [] [] = true := he
  obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt
  obtain ⟨h20, h4, hM, -, h26⟩ : chInv 7526 g := hx1.2.2.2.2
  have hcnd : ∀ c ∈ lf.conds, c.1.eval ((chL kk).envAt k g st.data) = c.2 := fun c hc => mem_of_allOf hcd hc
  have hdbl : ((dblS (.var 1327)).eval ((chL kk).envAt k g st.data)).toNat = 2 * (g 1327).toNat :=
    dblS_toNat (c := .var 1327) hM
  have hge := mxS_ge (env := (chL kk).envAt k g st.data) (sv (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) 1321)
    (.var 1327)
  simp only [reallocSz, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hsz
  rcases hsz with h5 | ⟨⟨⟨⟨⟨⟨e29, hov⟩, -⟩, heq⟩, e25⟩, e26⟩, hrcx⟩
  · /- the grown capacity below `5`: never, it is at least twice the capacity -/
    exfalso
    have h5' := hcnd _ h5
    revert h5'
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult]
    rw [show (BitVec.ofNat 64 5).toNat = 5 from rfl]
    intro h5'
    have h5'' : ((mxS (sv (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) 1321) (.var 1327)).eval
        ((chL kk).envAt k g st.data)).toNat < 5 := by simpa using h5'
    have h4' : 4 ≤ (g 1327).toNat := h4
    omega
  have hM' := rovfS_eval (hcnd _ hov)
  have heq' : g 1325 = g 1327 := by
    have h := hcnd _ heq
    simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval, v] using h
  have h4' : 4 ≤ (g 1327).toNat := h4
  have hrcx' : reg st1.data .rcx =
      (mxS (sv (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) 1321) (.var 1327)).eval ((chL kk).envAt k g st.data) <<< 4 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx, shl4_eval, e29]
  have hn : 0 < (reg st1.data .rcx).toNat := by rw [hrcx', shl4_toNat hM']; omega
  have hpw : PowTwo (reg st1.data .rdx).toNat :=
    ⟨3, by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (hregs (.rdx, .lit 8) (by simp))]; rfl⟩
  have hrdi : reg st1.data .rdi = g 1320 := hm.regs .rdi _ (hregs (.rdi, .var 1320) (by simp))
  have hrsi : reg st1.data .rsi = g 1327 <<< 4 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .bin .shl .W64 (.var 1327) (.lit 4)) (by simp)),
      shl4_eval]; rfl
  have hown : ∀ {σ : RtState} {d : MachineData}, xdAt T sc (Blk σ0 m0 T pool wp cell sc a) (chL kk).i σ g d →
      ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
        Owns (Blk σ0 m0 T pool wp cell sc a) T sc (chBlk g :: eBlocks g cap) σ d.dmem := fun {σ d} hx => by
    obtain ⟨⟨cap, hcp, ho⟩, -⟩ := hx
    refine ⟨cap, hcp, ?_⟩
    have ho' : Owns (Blk σ0 m0 T pool wp cell sc a) T sc (eBlocks g cap ++ [chBlk g]) σ d.dmem := by
      rw [← chunkB_blk h20]; exact ho
    exact ho'.perm (List.perm_append_singleton _ _)
  refine Eventually.mono (rl_rustRealloc hpre hS hSr hral (chL_plain kk)
    (fun r hr => by rw [show (chL kk).born = [8, 9] from rfl] at hr; simpa using hr) hCp hA hm hrsp hlb hpc hok'
    hp26 hkeys hres (fun j hj => hkr j (rlKeep_PRG hj)) (fun j hj => hexr j (rlKeep_PRG hj))
    (fun q hq => .inl (by simpa using hlim q (by simpa using hq))) hn hpw
    (X' := fun σ g' d => xdAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i σ g' d ∧ chMu C.i g' < chMu (chL kk).i g)
    (fun σ _ hx => ?_) fun σ σ' st2 _ hx hc hout => ?_)
    fun s h => .inl ⟨C, List.mem_append_right _ hC, _, pd_split h⟩
  · /- the block: part d's -/
    obtain ⟨cap, -, ho⟩ := hown hx
    rw [hrdi, hrsi]
    obtain ⟨hlv, hbk⟩ := ho.live _ (List.mem_cons_self ..)
    exact ⟨hlv, hbk, (ho.sub (List.cons_sublist_cons.mpr (List.nil_sublist _))).noLine⟩
  /- after it: the grown block part d's, or none -/
  have hg : ∀ j, rlKeep j = true → gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] []
      ((chL kk).envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkr j hj) (hexr j hj)
  have hgc : ∀ j, cdKeep j = true → gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] []
      ((chL kk).envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hkg j hj) (hexg j hj)
  have g25 : gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] [] ((chL kk).envAt k g st.data)
      st2.data 1325 = g 1325 := by rw [gC_gOf rfl]; unfold gOf; rw [e25]; rfl
  have g26 : gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] [] ((chL kk).envAt k g st.data)
      st2.data 1326 = g 1326 := by rw [gC_gOf rfl]; unfold gOf; rw [e26]; rfl
  have g29 : gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] [] ((chL kk).envAt k g st.data)
      st2.data 1329 =
      (mxS (sv (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) 1321) (.var 1327)).eval ((chL kk).envAt k g st.data) := by
    rw [gC_gOf rfl]; unfold gOf; rw [e29]
  have g28 : gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] [] ((chL kk).envAt k g st.data)
      st2.data 1328 = reg st2.data .rax := rfl
  obtain ⟨cap, hcp, ho⟩ := hown hx
  obtain ⟨-, hds, hrf, -, -⟩ := hx
  have hdC : dChunk C.i (gC (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) [(.rax, 1328)] []
      ((chL kk).envAt k g st.data) st2.data) =
      chunkB ((mxS (sv (σOf (exOf [(.rax, 1328)] []) (chL kk) C lf.S) 1321) (.var 1327)).eval
        ((chL kk).envAt k g st.data)) (reg st2.data .rax) := by
    rw [hCi]; show chunkB _ _ = _; rw [g29, g28]
  refine ⟨⟨⟨cap, caps_carry (fun j hj => hgc j (cdKeep_gl hj)) hcp, ?_⟩,
    hds.carry hg (fun j hj => hgc j (cdKeep_d hj)), RunsFit.carryR hrf hg,
    fun h => absurd (hCi.symm.trans h) (by decide), ?_⟩, ?_⟩
  · rw [eBlocks_carry hg (fun j hj => hgc j (cdKeep_gl hj)), hdC]
    rcases hout with ⟨h0, hlv⟩ | ⟨h0, hlv, hla, hblk⟩
    · simp only [chunkB, h0, ↓reduceIte, List.append_nil]
      exact (ho.sub (List.sublist_cons_self _ _)).keep hc fun b hb => by rw [hlv]; exact hb
    · simp only [chunkB, h0, ↓reduceIte]
      rw [hrdi, hrsi, hrcx'] at hlv
      rw [hrcx'] at hblk
      have := ho.realloc (List.mem_cons_self ..) (by rw [shl4_toNat hM']; omega) hblk hc hlv hla
      rw [List.erase_cons_head] at this
      exact this.perm (List.perm_append_singleton _ _).symm
  · rw [hCi]
    intro _
    show 4 ≤ (gC _ _ _ _ _ 1329).toNat ∧ (gC _ _ _ _ _ 1329).toNat ≤ capMax ∧
      (gC _ _ _ _ _ 1325).toNat < (gC _ _ _ _ _ 1329).toNat ∧
      gC _ _ _ _ _ 1326 = BitVec.ofNat 64 (16 * (gC _ _ _ _ _ 1325).toNat + 8)
    rw [g29, g25, g26, heq']
    rw [heq'] at h26
    exact ⟨by omega, hM', by omega, h26⟩
  · /- the measure: the length kept, one fewer slot left from `chG` on -/
    rw [hCi]
    show 4 * (capMax - (gC _ _ _ _ _ 1325).toNat) + 3 < 4 * (capMax + 1 - (g 1325).toNat)
    rw [g25]
    omega

/-! ## The chunks' steps, by tree -/

/-- **From `chA k`** (`chA_step`). -/
theorem chA_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chA kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chA kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chA kk).i g) [chB kk]) st := by
  rcases hk with rfl | rfl | rfl
  · exact chA_step hp hpre hS hA wchA1 (wchA1 ▸ okchA1) (wchA1 ▸ coChA1) (wchA1 ▸ lkChA1)
  · exact chA_step hp hpre hS hA wchA2 (wchA2 ▸ okchA2) (wchA2 ▸ coChA2) (wchA2 ▸ lkChA2)
  · exact chA_step hp hpre hS hA wchA3 (wchA3 ▸ okchA3) (wchA3 ▸ coChA3) (wchA3 ▸ lkChA3)

/-- **From `chB k`** (`chB_step`). -/
theorem chB_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chB kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chB kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chB kk).i g) [chL kk]) st := by
  rcases hk with rfl | rfl | rfl
  · exact chB_step hp hpre hS hA wchB1 (wchB1 ▸ okchB1) (wchB1 ▸ lkChB1)
  · exact chB_step hp hpre hS hA wchB2 (wchB2 ▸ okchB2) (wchB2 ▸ lkChB2)
  · exact chB_step hp hpre hS hA wchB3 (wchB3 ▸ okchB3) (wchB3 ▸ lkChB3)

/-- **From `chW k`** (`chW_step`). -/
theorem chW_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chW kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chW kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chW kk).i g) [chL kk]) st := by
  rcases hk with rfl | rfl | rfl
  · exact chW_step hp hpre hS hA wchW1 (wchW1 ▸ okchW1) (wchW1 ▸ lkChW1)
  · exact chW_step hp hpre hS hA wchW2 (wchW2 ▸ okchW2) (wchW2 ▸ lkChW2)
  · exact chW_step hp hpre hS hA wchW3 (wchW3 ▸ okchW3) (wchW3 ▸ lkChW3)

/-- **From `chN k`** (`chN_step`). -/
theorem chN_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chN kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chN kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chN kk).i g) [chW kk]) st := by
  rcases hk with rfl | rfl | rfl
  · exact chN_step hp hpre hS hA wchN1 (wchN1 ▸ okchN1) (wchN1 ▸ coChN1) (wchN1 ▸ lkChN1)
  · exact chN_step hp hpre hS hA wchN2 (wchN2 ▸ okchN2) (wchN2 ▸ coChN2) (wchN2 ▸ lkChN2)
  · exact chN_step hp hpre hS hA wchN3 (wchN3 ▸ okchN3) (wchN3 ▸ coChN3) (wchN3 ▸ lkChN3)

/-- **From `chG k`** (`chG_step`). -/
theorem chG_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chG kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chG kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chG kk).i g) [chN kk]) st := by
  rcases hk with rfl | rfl | rfl
  · exact chG_step hp hpre hS hA wchG1 (wchG1 ▸ okchG1) (wchG1 ▸ lkChG1) (wchG1 ▸ glChG1)
  · exact chG_step hp hpre hS hA wchG2 (wchG2 ▸ okchG2) (wchG2 ▸ lkChG2) (wchG2 ▸ glChG2)
  · exact chG_step hp hpre hS hA wchG3 (wchG3 ▸ okchG3) (wchG3 ▸ lkChG3) (wchG3 ▸ glChG3)

/-- **From the loop's head `chL k`** (`chL_step`): at `cc0`, `e80`, a slot's cut `chW k'` or the growth's
return `chG k'` (`k ≤ k'`), or a stop. -/
theorem chL_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    (hral : RustReallocSpec rt Sr) {kk : Nat} (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {st : MachineState}
    {g : Nat → BitVec 64} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chL kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chL kk).i) g st) :
    Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu (chL kk).i g)
      ([cc0, e80] ++ [1, 2, 3].map chW ++ [1, 2, 3].map chG)) st := by
  rcases hk with rfl | rfl | rfl
  · exact (chL_step hp hpre hS hSr hral (ws := [chW 1, chW 2, chW 3]) (gs := [chG 1, chG 2, chG 3]) (chW_tgts [1, 2, 3]) rfl
      (fun C hC => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
                      rcases hC with rfl | rfl | rfl <;> exact ⟨chG_plain _, rfl⟩)
      hA wchL1 (wchL1 ▸ okchL1) (wchL1 ▸ coChL1) (wchL1 ▸ lkChL1) (wchL1 ▸ glChL1)
      (wchL1 ▸ ccChL1) (wchL1 ▸ dcChL1)).mono fun _ h => h.imp_left fun ⟨B, hB, h⟩ =>
        ⟨B, by simp only [List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hB ⊢; tauto, h⟩
  · exact (chL_step hp hpre hS hSr hral (ws := [chW 2, chW 3]) (gs := [chG 2, chG 3]) (chW_tgts [2, 3]) rfl
      (fun C hC => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
                      rcases hC with rfl | rfl <;> exact ⟨chG_plain _, rfl⟩)
      hA wchL2 (wchL2 ▸ okchL2) (wchL2 ▸ coChL2) (wchL2 ▸ lkChL2) (wchL2 ▸ glChL2)
      (wchL2 ▸ ccChL2) (wchL2 ▸ dcChL2)).mono fun _ h => h.imp_left fun ⟨B, hB, h⟩ =>
        ⟨B, by simp only [List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hB ⊢; tauto, h⟩
  · exact (chL_step hp hpre hS hSr hral (ws := [chW 3]) (gs := [chG 3]) (chW_tgts [3]) rfl
      (fun C hC => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
                      rcases hC with rfl; exact ⟨chG_plain _, rfl⟩)
      hA wchL3 (wchL3 ▸ okchL3) (wchL3 ▸ coChL3) (wchL3 ▸ lkChL3) (wchL3 ▸ glChL3)
      (wchL3 ▸ ccChL3) (wchL3 ▸ dcChL3)).mono fun _ h => h.imp_left fun ⟨B, hB, h⟩ =>
        ⟨B, by simp only [List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hB ⊢; tauto, h⟩

/-! ## The chunks' loop to tree 0's `coarsen` -/

/-- **The chunks' loop's cuts**: for a next tree `kk` from 1 to 3, `chA`, `chB`, `chL`, `chW`, `chG`,
`chN`. -/
def ChLoop (A : Cut2) : Prop :=
  ∃ kk, (kk = 1 ∨ kk = 2 ∨ kk = 3) ∧
    (A = chA kk ∨ A = chB kk ∨ A = chL kk ∨ A = chW kk ∨ A = chG kk ∨ A = chN kk)

/-- **The chunks' loop ends**: from a cut of the loop (`ChLoop`) with part d's facts, at tree 0's
`coarsen` (`cc0`) or the failed growth (`e80`) with part d's facts, or at a stop. Each step lowers
the measure `chMu` (`loop`). -/
theorem ch_loop (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hral : RustReallocSpec rt Sr) {A : Cut2} (hAl : ChLoop A)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [cc0, e80]) st := by
  refine loop (fun n s => ∃ A, ChLoop A ∧ ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (PD rt σ0 m0 T pool wp cell dtpoff sc a A.i) g s ∧ chMu A.i g = n)
    (fun n s ⟨A, hAl, g, hA, hn⟩ => ?_) ⟨A, hAl, g, hA, rfl⟩
  subst hn
  have go : ∀ {Bs : List Cut2}, (∀ B ∈ Bs, B = cc0 ∨ B = e80 ∨ ChLoop B) →
      Eventually (step1 Host.exe) (XNextL k rt S σ0 T pool wp cell dtpoff sc a m0 (chMu A.i g) Bs) s →
      Eventually (step1 Host.exe) (fun s' => XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [cc0, e80] s' ∨
        ∃ n' < chMu A.i g, ∃ B, ChLoop B ∧ ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
          (PD rt σ0 m0 T pool wp cell dtpoff sc a B.i) g' s' ∧ chMu B.i g' = n') s :=
    fun hBs h => h.mono fun _ h' => by
      rcases h' with ⟨B, hB, g', hB', hlt⟩ | hs
      · rcases hBs B hB with rfl | rfl | hBl
        · exact .inl (.inl ⟨cc0, List.mem_cons_self .., g', hB'⟩)
        · exact .inl (.inl ⟨e80, List.mem_cons_of_mem _ (List.mem_cons_self ..), g', hB'⟩)
        · exact .inr ⟨_, hlt, B, hBl, g', hB', rfl⟩
      · exact .inl (.inr hs)
  obtain ⟨kk, hk, rfl | rfl | rfl | rfl | rfl | rfl⟩ := hAl
  · exact go (fun B hB => .inr (.inr ⟨kk, hk, .inr (.inl (List.mem_singleton.mp hB))⟩)) (chA_next hp hpre hS hk hA)
  · exact go (fun B hB => .inr (.inr ⟨kk, hk, .inr (.inr (.inl (List.mem_singleton.mp hB)))⟩))
      (chB_next hp hpre hS hk hA)
  · refine go (fun B hB => ?_) (chL_next hp hpre hS hSr hral hk hA)
    simp only [List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hB
    rcases hB with ((rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨1, .inl rfl, .inr (.inr (.inr (.inl rfl)))⟩)
    · exact .inr (.inr ⟨2, .inr (.inl rfl), .inr (.inr (.inr (.inl rfl)))⟩)
    · exact .inr (.inr ⟨3, .inr (.inr rfl), .inr (.inr (.inr (.inl rfl)))⟩)
    · exact .inr (.inr ⟨1, .inl rfl, .inr (.inr (.inr (.inr (.inl rfl))))⟩)
    · exact .inr (.inr ⟨2, .inr (.inl rfl), .inr (.inr (.inr (.inr (.inl rfl))))⟩)
    · exact .inr (.inr ⟨3, .inr (.inr rfl), .inr (.inr (.inr (.inr (.inl rfl))))⟩)
  · exact go (fun B hB => .inr (.inr ⟨kk, hk, .inr (.inr (.inl (List.mem_singleton.mp hB)))⟩))
      (chW_next hp hpre hS hk hA)
  · exact go (fun B hB => .inr (.inr ⟨kk, hk, .inr (.inr (.inr (.inr (.inr (List.mem_singleton.mp hB)))))⟩))
      (chG_next hp hpre hS hk hA)
  · exact go (fun B hB => .inr (.inr ⟨kk, hk, .inr (.inr (.inr (.inl (List.mem_singleton.mp hB))))⟩))
      (chN_next hp hpre hS hk hA)

/-- **From the chunks' `__rust_alloc` to tree 0's `coarsen`** (`chA k → cc0`): the chunks' loop ends
(`ch_loop`), the failed growth a stop (`e80_stop`). -/
theorem chA_cc0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hral : RustReallocSpec rt Sr) {kk : Nat}
    (hk : kk = 1 ∨ kk = 2 ∨ kk = 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (chA kk)
      (PD rt σ0 m0 T pool wp cell dtpoff sc a (chA kk).i) g st) :
    Eventually (step1 Host.exe) (XNextD k rt S σ0 T pool wp cell dtpoff sc a m0 [cc0]) st :=
  (ch_loop hp hpre hS hSr hral ⟨kk, hk, .inl rfl⟩ hA).bind fun _ h => by
    rcases h with ⟨B, hB, g', hB'⟩ | hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact .done _ (.inl ⟨cc0, List.mem_singleton_self _, g', hB'⟩)
      · exact (e80_stop hp hpre hS hB').mono fun _ h => .inr h
    · exact .done _ (.inr hs)

end

end

end ProverAsm.Bus.X64.Products.RL.CD
