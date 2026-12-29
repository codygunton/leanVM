module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Pos
public import ProverAsm.Runtime.Ranges

/-!
# `sample_queries_ordered`'s memory at its cuts

The regions of the cuts, what the walks and `duplex` write (`Low`, `El`), the numbers of the ranges (`QNums`), the
positions out in the block (`Elems`), and what the block's next word needs to be a region (`elem_fresh`). The facts on
the runtime, the transcript and the block are `NewVec`'s, with a frame of `176` bytes and a block of `8 count`.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The number of positions, RCX at the entry. -/
abbrev nOf (m0 : MachineData) : Nat := (reg m0 .rcx).toNat

/-- What `malloc` did and memory since. -/
abbrev MalQ [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (m0 : MachineData) (buf : BitVec 64)
    (d : MachineData) : Prop := NewVec.Mal frameSize (8 * nOf m0) rt Sm N σ m0 buf d

/-- The outer memory. -/
abbrev OutQ (N : Nat) (σ : RtState) (m0 : MachineData) : BitVec 64 → Prop := NewVec.Out frameSize N σ m0

/-- The block's bytes written: the first `8 R12`. -/
def Hh (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 21) (8 * (g 28).toNat) a

/-- No heap before the loop. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- A byte of the stack below the entry's RSP, of the result or of the transcript's state. -/
def Low (N : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - N ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
    ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) ∨
    ((reg m0 .rsi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 240)

/-- A byte of the block's word `c`. -/
def El (buf : BitVec 64) (c : Nat) (a : BitVec 64) : Prop :=
  buf.toNat + 8 * c ≤ a.toNat ∧ a.toNat < buf.toNat + 8 * c + 8

/-- The positions `out` are the block's first words. -/
def Elems (d : DataMem) (buf : BitVec 64) (out : List Nat) : Prop :=
  ∀ j (h : j < out.length), UsizeAt d (buf + BitVec.ofNat 64 (8 * j)) out[j]

/-- **The numbers of the ranges** at a cut after `malloc`. -/
structure QNums (N : Nat) (m0 : MachineData) (g : Nat → BitVec 64) [Kraken.Labels] : Prop where
  pre : NewVec.Nums N m0
  b : NewVec.BNums N (8 * nOf m0) m0 (g 21)
  f : (g 17).toNat = (rspOf m0).toNat - 176
  s : (rspOf m0 - BitVec.ofNat 64 N).toNat = (rspOf m0).toNat - N
  fN : 176 ≤ N

end

public section

/-! ## Regions -/

theorem regions_base [Kraken.Labels] {c : Cut} (hrs : c.rs = baseRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 184), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 240), (g 18, 8)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

theorem regions_loop [Kraken.Labels] {c : Cut} (hrs : c.rs = baseRs ++ [(30, 8)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} :
    (c.env g d ret).regions =
      [(g 17, 184), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 240), (g 18, 8), (g 30, 8)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

/-- A byte in the ranges `lim` of the regions 0, 1, 2 and 4, as numbers. -/
theorem inLim_num {env : Env} {f o p e : BitVec 64} (h0 : env.regions[0]? = some (f, 184))
    (h1 : env.regions[1]? = some (o, 24)) (h2 : env.regions[2]? = some (p, 240))
    (h4 : ∀ x, env.regions[4]? = some x → x.1 = e) {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 176)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 240)) || (q.1 == 4 && decide (q.2.2 ≤ 8))) = true)
    {a : BitVec 64} (h : InLim env lim a) :
    (f.toNat ≤ a.toNat ∧ a.toNat < f.toNat + 176) ∨ (o.toNat ≤ a.toNat ∧ a.toNat < o.toNat + 24) ∨
      (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 240) ∨
      ((∃ q ∈ lim, q.1 = 4) ∧ e.toNat ≤ a.toNat ∧ a.toNat < e.toNat + 8) := by
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  have hq' := List.all_eq_true.mp hlim q hq
  obtain ⟨r, lo, hi⟩ := q
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq' hb ha1 ha2
  rcases hq' with ((⟨rfl, hh⟩ | ⟨rfl, hh⟩) | ⟨rfl, hh⟩) | ⟨rfl, hh⟩
  · rw [h0] at hb
    cases hb
    exact .inl ⟨by omega, by omega⟩
  · rw [h1] at hb
    cases hb
    exact .inr (.inl ⟨by omega, by omega⟩)
  · rw [h2] at hb
    cases hb
    exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  · have he := h4 _ hb
    simp only at he
    subst he
    exact .inr (.inr (.inr ⟨⟨_, hq, rfl⟩, by omega, by omega⟩))

/-- The heap's range in the last edge's writes. -/
theorem inLim_limP {env : Env} {l : List (Nat × Nat × Nat)} {a : BitVec 64} (h : InLim env (l ++ limP) a) :
    InLim env (l ++ lim0) a ∨ InLim env [(4, 0, 8)] a := by
  obtain ⟨q, hq, hr⟩ := h
  simp only [limP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | rfl | rfl
  · exact .inl ⟨q, List.mem_append_left _ hq, hr⟩
  · exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hr⟩
  · exact .inr ⟨_, List.mem_singleton_self _, hr⟩

/-! ## Bytes -/

/-- **24 bytes a walk copied** to `o` in region `r` by three 8-byte loads and stores. -/
theorem copy24_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hsz : o + 24 ≤ sz) {r' o' : Nat}
    {bs : List UInt8} (hlen : bs.length = 24) (hsrc : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs)
    (hw : ∀ j < 24, findWrite r (o + j) S.mem = some (.load r' (o' + 8 * (j / 8)) 8, j % 8)) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  intro j hj
  have hj24 : j < 24 := hlen ▸ hj
  rw [addr_add, hm.mem r b sz hb (o + j) (by omega)]
  unfold memByte
  rw [hw j hj24]
  simp only [Sym.eval]
  rw [byteOf_load (Nat.mod_lt _ (by decide)) le_rfl, show o' + 8 * (j / 8) + j % 8 = o' + j by omega, ← addr_add,
    hsrc j hj]
  rfl

/-- The state where a walk writes nothing in its region. -/
theorem fsAt_none [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {b : BitVec 64}
    (hb : env.regions[2]? = some (b, 240)) {s : Sponge} (h : FsAt env.mem0 b s)
    (hw : ∀ j < 240, findWrite 2 j S.mem = none) : FsAt m.dmem b s := by
  obtain ⟨B, hB, hat⟩ := h
  refine ⟨B, hB, fun j hj ↦ ?_⟩
  have hj' : j < 240 := by rw [NativeProver.Transcript.length_stateBytes hB] at hj; exact hj
  rw [hm.mem 2 b 240 hb j hj']
  unfold memByte
  rw [hw j hj']
  exact hat j hj

/-- **The ground's challenge taken**: the tag cleared, the challenge's 24 bytes, the state after `sample`. -/
theorem ground_taken [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {b : BitVec 64}
    (hb : env.regions[2]? = some (b, 240)) {s : Sponge} (h : FsAt env.mem0 b s) {c : E} (hg : s.ground = some c)
    (h0 : ∀ i < 8, findWrite 2 (0 + i) S.mem = some (.lit 0, i))
    (hw : ∀ j < 232, findWrite 2 (8 + j) S.mem = none) :
    BytesAt env.mem0 (env.base 2 + BitVec.ofNat 64 8) (sampled s).1.toBytes ∧ FsAt m.dmem b (sampled s).2 := by
  obtain ⟨B, hB, hat⟩ := h
  obtain ⟨-, hchal, -⟩ := NativeProver.Transcript.stateBytes_ground hB hg
  have h0' := hm.bytesAt_write (n := 8) hb (o := 0) (by omega) h0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0'
  obtain ⟨B', hB', -, hat'⟩ := SampleVec.fsAt_cleared ⟨B, hB, hat⟩ h0' fun j hj ↦ by
    rw [hm.mem 2 b 240 hb (8 + j) (by omega)]
    unfold memByte
    rw [hw j hj]
  refine ⟨?_, _, (NativeProver.Transcript.stateBytes_ground hB' hg).2.2, hat'⟩
  rw [Env.base_eq hb, ← hchal]
  exact SampleVec.BytesAt.take (BytesAt.drop hat 8) 24

/-- The state with the tag cleared, no challenge waiting. -/
theorem fsAt_untagged [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {b : BitVec 64}
    (hb : env.regions[2]? = some (b, 240)) {s : Sponge} (h : FsAt env.mem0 b s) (hg : s.ground = none)
    (h0 : ∀ i < 8, findWrite 2 (0 + i) S.mem = some (.lit 0, i))
    (hw : ∀ j < 232, findWrite 2 (8 + j) S.mem = none) : FsAt m.dmem b s := by
  obtain ⟨B, hB, hat⟩ := h
  have h0' := hm.bytesAt_write (n := 8) hb (o := 0) (by omega) h0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0'
  obtain ⟨B', hB', -, hat'⟩ := SampleVec.fsAt_cleared ⟨B, hB, hat⟩ h0' fun j hj ↦ by
    rw [hm.mem 2 b 240 hb (8 + j) (by omega)]
    unfold memByte
    rw [hw j hj]
  refine ⟨B', hB', ?_⟩
  rwa [← NativeProver.Transcript.take_tag hB' hg, List.take_append_drop] at hat'

/-! ## Conditions -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem ge_cond (h : (SBool.cmp .ult .W64 a b).not.eval env = true) : (b.eval env).toNat ≤ (a.eval env).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

theorem lt_cond (h : (SBool.cmp .ult .W64 a b).not.eval env = false) : (a.eval env).toNat < (b.eval env).toNat := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] using h

theorem eq_cond (h : (SBool.cmp .eq .W64 a b).not.eval env = false) : a.eval env = b.eval env := by
  simpa only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] using h

theorem gt_cond {m : Nat} (hm : m < 2 ^ 64) (h : ((SBool.cmp .ult .W64 a (.lit m)).not.and
    (SBool.cmp .eq .W64 a (.lit m)).not).eval env = true) : m < (a.eval env).toNat := by
  have em : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [em] at h1
  have : (a.eval env).toNat ≠ m := fun he ↦ h2 (BitVec.eq_of_toNat_eq (he.trans em.symm))
  omega

/-- The next index. -/
theorem succ_eval {v : Nat} (h : (a.eval env).toNat = v) (hv : v + 1 < 2 ^ 64) :
    ((Sym.bin .add .W64 a (.lit 1)).eval env).toNat = v + 1 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
  omega

end

/-! ## Numbers -/

section
variable [Kraken.Labels] {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData}

omit [Kraken.Labels] in
theorem frame_eq (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0) :
    rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by rw [← h17, BitVec.add_sub_cancel]

theorem qnums (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) (hmal : MalQ rt Sm N σ m0 (g 21) d)
    (hne : g 21 ≠ 0) (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0) : QNums N m0 g := by
  have hf := h.base.frame_toNat hN
  rw [frame_eq h17] at hf
  exact ⟨h.base.nums, NewVec.Mal.bnums h.base hmal hne, hf, h.base.stack_toNat, hN⟩

/-- A walk's byte in the frame, the result or the state is a `Low` one. -/
theorem low_of (hl : QNums N m0 g) {a : BitVec 64}
    (h : ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 176) ∨
      ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) ∨
      ((reg m0 .rsi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 240)) : Low N m0 a := by
  have hf := hl.f
  have hfN := hl.fN
  have hN := hl.pre.hN
  unfold Low
  omega

/-- **A `Low` byte is one the function writes.** -/
theorem W_of_low (hl : QNums N m0 g) (hN : frameSize ≤ N) {a : BitVec 64} (h : Low N m0 a) :
    NewVec.W frameSize (8 * nOf m0) N m0 (g 21) a := by
  have hs := hl.s
  have hr8 := hl.pre.r8
  have hNr := hl.pre.hN
  have hon := hl.pre.outNw
  have hpn := hl.pre.psNw
  have hfb : (rspOf m0 - BitVec.ofNat 64 frameSize).toNat = (rspOf m0).toNat - 176 := by
    rw [toNat_sub_of_le _ _ (by simp only [frameSize] at *; rw [BitVec.toNat_ofNat]; omega)]
    rfl
  have hN' : 176 ≤ N := hN
  rcases h with h | h | h
  · by_cases hlt : a.toNat < (rspOf m0).toNat - 176
    · refine .inr (.inl ?_)
      unfold NewVec.Below
      rw [inRange_iff (by rw [hs]; omega), hs]
      simp only [frameSize]
      omega
    · refine .inl ?_
      unfold NewVec.Frame
      rw [inRange_iff (by rw [hfb]; simp only [frameSize]; omega), hfb]
      simp only [frameSize]
      omega
  · exact .inr (.inr (.inl (by rw [inRange_iff hon]; omega)))
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [inRange_iff (by simp only [stateSize]; omega)]
    simp only [stateSize]
    omega

/-- **A byte of the word `c < n` is one the function writes.** -/
theorem W_of_el (hl : QNums N m0 g) {c : Nat} (hc : c < nOf m0) {a : BitVec 64} (h : El (g 21) c a) :
    NewVec.W frameSize (8 * nOf m0) N m0 (g 21) a := by
  have hnw := hl.b.nw
  unfold El at h
  refine .inr (.inr (.inr (.inr ?_)))
  rw [inRange_iff (by omega)]
  omega

/-- The address of the block's word `c`. -/
theorem el_toNat (hl : QNums N m0 g) {c : Nat} (hc : c < nOf m0) :
    (g 21 + BitVec.ofNat 64 (8 * c)).toNat = (g 21).toNat + 8 * c :=
  toNat_add_ofNat _ _ (by have := hl.b.nw; omega)

/-! ## The positions out -/

/-- **The positions out stay** where memory changed only in `Low` bytes and in a later word of the block. -/
theorem Elems.keep (hl : QNums N m0 g) {d d' : DataMem} {out : List Nat} {c : Nat} (hlen : out.length ≤ c)
    (hc : c ≤ nOf m0) (he : Elems d (g 21) out) {V : BitVec 64 → Prop} (hs : SameOutside d d' V)
    (hV : ∀ a, V a → Low N m0 a ∨ El (g 21) c a) : Elems d' (g 21) out := by
  intro j hj
  have hb := hl.b
  have hnw := hb.nw
  have hst := hb.st
  have hout := hb.out
  have hps := hb.ps
  have hNr := hl.pre.hN
  refine usizeAt_congr (he j hj) fun t ht ↦ hs _ fun hv ↦ ?_
  have ha : (g 21 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t).toNat = (g 21).toNat + 8 * j + t := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have h := hV _ hv
  unfold Low El at h
  rw [ha] at h
  omega

omit [Kraken.Labels] in
/-- One position more. -/
theorem Elems.snoc {d : DataMem} {buf : BitVec 64} {out : List Nat} {q : Nat} (he : Elems d buf out)
    (hq : UsizeAt d (buf + BitVec.ofNat 64 (8 * out.length)) q) : Elems d buf (out ++ [q]) := fun j hj ↦ by
  rcases Nat.lt_or_ge j out.length with h | h
  · rw [List.getElem_append_left h]
    exact he j h
  · obtain rfl : j = out.length := by simp at hj; omega
    simpa using hq

omit [Kraken.Labels] in
/-- The heap after the word `R12`. -/
theorem hh_next {g g' : Nat → BitVec 64} (h21 : g' 21 = g 21) (h28 : (g' 28).toNat = (g 28).toNat + 1)
    (hnw : (g 21).toNat + 8 * (g 28).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64}
    (h : Hh g a ∨ El (g 21) (g 28).toNat a) : Hh g' a := by
  unfold Hh El at *
  rw [h21, h28]
  rcases h with h | h
  · exact InRange.mono h (by omega)
  · rw [inRange_iff (by omega)]
    omega

/-- **The block's word `c` is a fresh region at the inner head.** -/
theorem elem_fresh (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N)
    (hmal : MalQ rt Sm N σ m0 (g 21) d) (hne : g 21 ≠ 0) (hlab : NewVec.Labs g)
    (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0) (hdi : g Reg64.rdi.idx = reg m0 .rdi)
    (hsi : g Reg64.rsi.idx = reg m0 .rsi) {c : Nat} (hc : c < nOf m0)
    (h30 : g 30 = g 21 + BitVec.ofNat 64 (8 * c)) : Fresh2 m0 d (OutQ N σ m0) hI g 4 := by
  have hl := qnums h hN hmal hne h17
  have hb := hl.b
  obtain ⟨-, hbmap, hborn⟩ := hmal.handed hne
  have hf := hl.f
  have hfN := hl.fN
  have hnw := hb.nw
  have he : (g 30).toNat = (g 21).toNat + 8 * c := by rw [h30, el_toNat hl hc]
  intro r hr b n hbn
  have hrs : (hI.regions g)[r]? = (hI.rs[r]?).map fun p ↦ (g p.1, p.2) := Cut.regions_get _ _ _
  have hlen : hI.rs.length = 5 := rfl
  obtain rfl : r = 4 := by
    by_contra hne4
    rw [hrs, List.getElem?_eq_none (by omega)] at hbn
    cases hbn
  simp only [hrs, show hI.rs[4]? = some (30, 8) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [he]; omega,
    fun r2 b2 n2 hr2 hb2 _ ↦ ?_, fun h' ↦ absurd (by decide) h', fun _ i hi ↦ ?_⟩
  · have := hbmap (8 * c + i) (by omega)
    rwa [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [Cut.regions_get] at hb2
    unfold Apart
    rw [he]
    have : r2 < 4 := by
      by_contra h4
      have : r2 = 4 ∨ 5 ≤ r2 := by omega
      rcases this with rfl | h5
      · exact hr2 rfl
      · rw [List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    have hst := hb.st
    have hout := hb.out
    have hps := hb.ps
    have hgot := hb.got
    have := hl.pre.hN
    have := hl.pre.r8
    rw [← hdi] at hout
    rw [← hsi] at hps
    rw [← hlab] at hgot
    interval_cases r2 <;>
      simp only [show hI.rs = baseRs ++ [(30, 8)] from rfl, baseRs, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;>
      obtain ⟨rfl, rfl⟩ := hb2 <;> omega
  · rw [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hborn (8 * c + i) (by omega)).imp_left .inl

/-- The aligned word at `32(%rsp)`. -/
theorem bounds_align (h : CallPre rt N σ sp pf os ph D m0) {c : Cut2} (hrs : c.rs = baseRs)
    (hbd : c.bounds = [alignFactAt 0 40 16]) {ret : BitVec 64} (hl : QNums N m0 g) :
    ∀ q ∈ c.bounds, (q.1.eval (c.env g d ret)).toNat < q.2 := by
  have hb0 : (c.env g d ret).base 0 = g 17 := by simp [Env.base, regions_base (c := c.toCut) hrs]
  have hs := h.base.rsp16
  have hr8 := hl.pre.r8
  have hf := hl.f
  have hN := hl.pre.hN
  have hfN := hl.fN
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have and15 : ∀ v : BitVec 64, (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := fun v ↦ by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb0, BitVec.ofInt_natCast, and15,
    show (16 - 1 : Nat) = 15 from rfl]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 40) (by omega), hf, h64]
  rw [h64] at hr8
  omega

/-- The regions of the cuts before the inner loop are no outer memory. -/
theorem base_out (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) {c : Cut} (hrs : c.rs = baseRs)
    (hlab : NewVec.Labs g) (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0)
    (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ OutQ N σ m0 (b + BitVec.ofNat 64 i) := by
  have hnums := h.base.nums
  have hf := h.base.frame_toNat hN
  rw [frame_eq h17] at hf
  have hs := h.base.stack_toNat
  have hNr := hnums.hN
  have hr8 := hnums.r8
  have hpn := hnums.psNw
  intro r b n hb i hi
  rw [Cut.regions_get, hrs] at hb
  match r, hb with
  | 0, hb =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [frameSize] at hf hN
    have hp : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := toNat_add_ofNat _ _ (by omega)
    rintro (h' | h')
    · refine h.base.rtPre.2.2.2.1 _ ?_ h'
      unfold scratchRet
      rw [inRange_iff (by rw [hs]; omega), hs, hp]
      omega
    · unfold NewVec.Below at h'
      rw [inRange_iff (by rw [hs]; omega), hs, hp] at h'
      simp only [frameSize] at h'
      omega
  | 1, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hdi]
    rintro (h' | h')
    · exact h.base.own_out (ProverAsm.Commit.X64.inRange_add _ hi) h'
    · exact h.base.not_below hnums.out hnums.outNw hi h'
  | 2, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hsi]
    rintro (h' | h')
    · exact h.base.own_ps (ProverAsm.Commit.X64.inRange_add _ (by simp only [psSize]; omega)) h'
    · exact h.base.not_below (n := 240) (by have := hnums.ps; omega) (by omega) hi h'
  | 3, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 18 = gotAddr "malloc" from hlab]
    have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
    rintro (h' | h')
    · exact (h.base.rtPre.2.2.2.2.1.1 "malloc" hm).2.2 i hi h'
    · refine h.base.rtPre.2.2.2.2.2 "malloc" hm i hi ?_
      unfold scratchRet
      unfold NewVec.Below at h'
      rw [inRange_iff (by rw [hs]; omega)] at h' ⊢
      rw [hs] at h' ⊢
      omega
  | _ + 4, hb => simp [baseRs] at hb

end

end

end ProverAsm.Transcript.X64Tier.SampleQueries
