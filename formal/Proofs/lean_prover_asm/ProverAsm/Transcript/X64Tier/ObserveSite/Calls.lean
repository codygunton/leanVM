module

public import ProverAsm.Contract.Prove.AddScalarSite
public import ProverAsm.Transcript.X64Tier.Announce.Spec
public import ProverAsm.Transcript.X64Tier.Callees
public import ProverAsm.Bus.X64.BalanceCallees.Send
import ProverAsm.Bus.X64.ProductsInto.Facts

/-!
# The two calls of an inlined `add_scalar`, for any frame

A fragment of `Contract.AddScalarSite` calls `observe` and then `send`. What its walks must show at each call is
`AtCall`: the arguments, the scalar in the spill slot, the Fiat-Shamir state, and that only the stack below RSP, the
written slots and the state changed. From it:

- `observe_pre`, `observe_back`: `observe`'s precondition at its call, and the state at its return (`Back`);
- `send_pre`, `send_post`: `send`'s precondition at its call, and `SitePost` at its return.

The rest is what a walk over such a frame needs: `lim_num` (what it writes, by address), `fs_walk` (it keeps the
state), `spill` (the spilled words), `frame_some`, `slot_byte` and `wf` (the frame region), `align_slot`, the
ghosts of the cuts (`ghosts`).
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-! ## The regions as numbers -/

theorem apart_not {a b p : BitVec 64} {n l : Nat} (h : Apart a n b l) (na : NoWrap a n) (nb : NoWrap b l)
    (h1 : InRange a n p) (h2 : InRange b l p) : False := by
  rw [inRange_iff na] at h1
  rw [inRange_iff nb] at h2
  unfold Apart at h
  omega

/-- The stack below RSP with the bytes above it ends that far above RSP. -/
theorem sum_stk {r S : Nat} (h : S ≤ r) (F : Nat) : r - S + (S + F) = r + F := by omega

/-- What the fragment writes up to the call of `send`: the Fiat-Shamir state, the stack below RSP and the written
slots. -/
@[expose] def Wr (s : Site) (S : Nat) (ps : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange ps stateSize p ∨ ((rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat) ∨
    ∃ w ∈ s.writes, (rspOf m).toNat + w.1 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + w.1 + w.2

/-- **The state `d` at a call** of the fragment that started in `m`: RSP at the return slot, the `ProverState` in RDI,
the frame's slot `o` in RSI, the scalar's bytes there, the Fiat-Shamir state `sponge'`. -/
structure AtCall [Kraken.Labels] (s : Site) (S o : Nat) (sponge' : Sponge) (x : E) (ps : BitVec 64)
    (m d : MachineData) : Prop where
  df : d.df = false
  rsp : rspOf d = Fragment.fragBase m
  rdi : reg d .rdi = ps
  rsi : reg d .rsi = frameAt m o
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr s S ps m)
  fs : FsAt d.dmem ps sponge'
  xAt : BytesAt d.dmem (frameAt m o) x.toBytes

/-- **The state `d` at `observe`'s return**, from the state `d0` at its call. -/
structure Back [Kraken.Labels] (s : Site) (S : Nat) (sponge' : Sponge) (ps : BitVec 64) (m d0 d : MachineData) :
    Prop where
  df : d.df = false
  rsp : rspOf d = rspOf m
  regs : ∀ r, calleeSaved r = true → reg d r = reg d0 r
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr s S ps m)
  fs : FsAt d.dmem ps sponge'
  slots : ∀ i < s.frame, d.dmem.get? (frameAt m i) = d0.dmem.get? (frameAt m i)

section
variable [Kraken.Labels] {s : Site} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

/-- The stack and the frame do not wrap around. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.nums (hp : SiteAt s rt S σ sponge proof openings h ps m) :
    S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + s.frame ≤ 2 ^ 64 ∧
      (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
  have h1 := hp.rtPre.1.1
  have hsN := Fragment.sub_toNat h1
  have h2 := hp.apart.1 _ List.mem_cons_self
  unfold NoWrap at h2
  simp only at h2
  rw [hsN, sum_stk h1] at h2
  exact ⟨h1, h2, hsN⟩

/-- The regions the fragment uses, pairwise apart. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.geo (hp : SiteAt s rt S σ sponge proof openings h ps m) :
    (NoWrap (rspOf m - BitVec.ofNat 64 S) (S + s.frame) ∧ NoWrap Statement.TranscriptTier.rcAddr rcSize ∧
      NoWrap ps 288 ∧ ∀ b ∈ h.blocks, NoWrap b.1 b.2) ∧
    (Apart (rspOf m - BitVec.ofNat 64 S) (S + s.frame) Statement.TranscriptTier.rcAddr rcSize ∧
      Apart (rspOf m - BitVec.ofNat 64 S) (S + s.frame) ps 288 ∧
      ∀ b ∈ h.blocks, Apart (rspOf m - BitVec.ofNat 64 S) (S + s.frame) b.1 b.2) ∧
    Apart Statement.TranscriptTier.rcAddr rcSize ps 288 ∧ ∀ b ∈ h.blocks, Apart ps 288 b.1 b.2 := by
  have h1 := hp.apart
  simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h1
  obtain ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, ⟨c2, -⟩, d1, -⟩ := h1
  exact ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, c2, d1⟩

/-- A byte of the stack or the frame, by its address. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.stk (hp : SiteAt s rt S σ sponge proof openings h ps m)
    {p : BitVec 64} : InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) p ↔
      (rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat + s.frame := by
  obtain ⟨h1, h2, h3⟩ := hp.nums
  rw [inRange_iff (by rw [h3, sum_stk h1]; exact h2), h3, sum_stk h1]
  omega

theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.slotN (hp : SiteAt s rt S σ sponge proof openings h ps m)
    {o : Nat} (ho : o < s.frame) : (frameAt m o).toNat = (rspOf m).toNat + o := by
  have := hp.nums.2.1
  exact toNat_add_ofNat _ _ (by omega)

omit [Kraken.Labels] in
/-- A written byte is the state's, below RSP or in the frame. -/
theorem Wr.num (ok : s.Ok) {p : BitVec 64} (hw : Wr s S ps m p) : InRange ps stateSize p ∨
    ((rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat) ∨
    ((rspOf m).toNat ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + s.frame) := by
  rcases hw with hw | hw | ⟨w, hw, h1, h2⟩
  · exact .inl hw
  · exact .inr (.inl hw)
  · have := ok.writes w hw
    exact .inr (.inr (by omega))

/-- **What is written before `send` is held**: a byte that is not the runtime's, in no GOT slot, in no block and in
neither `Vec`'s header. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.held (hp : SiteAt s rt S σ sponge proof openings h ps m)
    (ok : s.Ok) {p : BitVec 64} (hw : Wr s S ps m p) :
    ¬ σ.own p ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p) ∧
      (∀ b ∈ h.blocks, ¬ InRange b.1 b.2 p) ∧ ¬ InRange (ps + BitVec.ofNat 64 240) 48 p := by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := hp.geo
  have hSS : stateSize = 240 := rfl
  have h88 := ok.psSlot
  have hin240 : InRange (ps + BitVec.ofNat 64 240) 48 p → InRange ps 288 p ∧ ps.toNat + 240 ≤ p.toNat := fun hi => by
    have w4' : ps.toNat + 288 ≤ 2 ^ 64 := w4
    have hN := toNat_add_ofNat ps 240 (by omega)
    rw [inRange_iff (by rw [hN]; omega), hN] at hi
    rw [inRange_iff w4']
    omega
  rcases hw.num ok with hw | hw
  · have h1 : InRange ps 288 p := InRange.mono hw (by decide)
    refine ⟨hp.own p ⟨(ps, psSize), by simp, h1⟩, fun l hl i hi he => hp.gotPs l hl i hi (by rw [he]; exact h1),
      fun b hb hc => apart_not (a6 b hb) w4 (w5 b hb) h1 hc, fun hc => ?_⟩
    have h2 := (hin240 hc).2
    have w4' : ps.toNat + 288 ≤ 2 ^ 64 := w4
    rw [inRange_iff (by omega)] at hw
    omega
  · have h1 : InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) p := hp.stk.mpr (by omega)
    have h2 : scratchRet m S p ∨ InRange (rspOf m) s.frame p := by
      rcases hw with hw | hw
      · refine .inl ?_
        unfold scratchRet
        rw [inRange_iff (by rw [n3]; omega), n3]
        omega
      · refine .inr ?_
        rw [inRange_iff n2]
        omega
    refine ⟨?_, fun l hl i hi he => ?_, fun b hb hc => apart_not (a4 b hb) w1 (w5 b hb) h1 hc,
      fun hc => apart_not a3 w1 w4 h1 (hin240 hc).1⟩
    · rcases h2 with h2 | h2
      · exact hp.rtPre.2.2.2.1 p h2
      · exact hp.own p ⟨(rspOf m, s.frame), by simp, h2⟩
    · rcases h2 with h2 | h2
      · exact hp.rtPre.2.2.2.2.2 l hl i hi (by rw [he]; exact h2)
      · exact hp.got l hl i hi (by rw [he]; exact h2)

omit [Kraken.Labels] in
/-- The `ProverState`'s blocks are live. -/
theorem blocks_live {d : DataMem} {a : BitVec 64} (hps : ProverStateAt σ d a sponge proof openings h) :
    ∀ b ∈ h.blocks, b ∈ σ.live := by
  obtain ⟨-, hpf, -, hob, hlen, hsl, -⟩ := hps
  intro b hb
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨v, hv, hb⟩
  · exact (hpf.2.1 b hb).1
  · exact (hob b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ((hsl i (hlen ▸ hi) hi).2.1 b hb).1

/-! ## The frame region of a walk -/

/-- The frame region, with the return slot, is data memory. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.frame_some
    (hp : SiteAt s rt S σ sponge proof openings h ps m) (hS : 8 ≤ S) :
    ∀ i < s.frame + 8, (m.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 i)).isSome := fun i hi => by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  by_cases h8 : 8 ≤ i
  · rw [Init.frag_at m h8]
    exact hp.frame _ (by omega)
  · have h1 := hp.rtPre.1.2.2 (S - 8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + i) = Fragment.fragBase m + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by rw [n3]; omega), n3,
          toNat_add_ofNat _ _ (by rw [Fragment.fragBase_toNat (by omega)]; omega),
          Fragment.fragBase_toNat (by omega)]
        omega)] at h1

/-- The bytes of a word of the frame, at the region's offsets. -/
theorem slot_byte {d : DataMem} {o : Nat} {a : BitVec 64}
    (ha : ProverAsm.Runtime.WordAt d (frameAt m o) 8 a.toNat) {i : Nat} (hi : i < 8) :
    d.get? (Fragment.fragBase m + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf a i) := by
  have h2 := Announce.bytes_of_wordAt ha hi
  rw [Init.frame_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
  rw [Init.frag_at m (by omega), show o + 8 + i - 8 = o + i by omega]
  exact h2

/-- A walk's writes fit: the return slot and the written slots, by the region's offsets. -/
@[expose] def LimOk (s : Site) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ ∃ w ∈ s.writes, w.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ w.1 + w.2 + 8)

omit [Kraken.Labels] in
/-- What a walk writes, by address. -/
theorem lim_num {lim : List (Nat × Nat × Nat)} (hl : LimOk s lim) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) (hS : 8 ≤ S) (h8 : 8 ≤ (rspOf m).toNat) {a : BitVec 64}
    (ha : InLim env lim a) : ((rspOf m).toNat ≤ a.toNat + S ∧ a.toNat < (rspOf m).toNat) ∨
      ∃ w ∈ s.writes, (rspOf m).toNat + w.1 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + w.1 + w.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq0, hq'⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [Fragment.fragBase_toNat h8] at h1 h2
  rcases hq' with hq' | ⟨w, hw, h3, h4⟩
  · by_cases hlt : a.toNat < (rspOf m).toNat
    · exact .inl ⟨by omega, hlt⟩
    · omega
  · exact .inr ⟨w, hw, by omega, by omega⟩

/-- A walk keeps the Fiat-Shamir state. -/
theorem fs_walk (hp : SiteAt s rt S σ sponge proof openings h ps m) (ok : s.Ok) {lim : List (Nat × Nat × Nat)}
    (hl : LimOk s lim) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) (hS : 8 ≤ S)
    {d d' : DataMem} {sponge' : Sponge} (hf : FsAt d ps sponge') (hs : SameOutside d d' (InLim env lim)) :
    FsAt d' ps sponge' := by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := hp.geo
  refine FsAt.keep hf hs fun i hi ha => ?_
  refine apart_not a3 w1 w4 (hp.stk.mpr ?_) (inRange_add _ (Nat.lt_of_lt_of_le hi (by decide)))
  rcases lim_num hl h0 hS (by omega) ha with ha | ⟨w, hw, ha⟩
  · omega
  · have := ok.writes w hw
    omega

omit [Kraken.Labels] in
/-- Words of the scalar in the spill slot are its bytes. -/
theorem spilled {v : Nat → BitVec 64} (hv : ∀ t < 3, ∀ i < 8, x.toBytes[8 * t + i]? = some (Sym.byteOf (v t) i))
    {d : DataMem} {o : Nat}
    (hs : ∀ t < 3, ∀ i < 8, d.get? (frameAt m (o + 8 * t + i)) = some (Sym.byteOf (v t) i)) :
    BytesAt d (frameAt m o) x.toBytes := by
  intro i hi
  have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have h1 := hs (i / 8) (by omega) (i % 8) (by omega)
  have h2 := hv (i / 8) (by omega) (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega, List.getElem?_eq_getElem hi] at h2
  rw [show o + 8 * (i / 8) + i % 8 = o + i by omega, ← Init.frame_add] at h1
  exact h1.trans h2.symm

/-- The spilled words after a walk whose last writes there are `q`. -/
theorem spill {env : Env} {n : Nat} (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) {T : SState}
    {d : MachineData} (hm : Match env T d) {v : Nat → BitVec 64} {q : Nat → Sym}
    (hq : ∀ t < 3, (q t).eval env = v t) {o : Nat} (hn : o + 32 ≤ n)
    (hw : ∀ t < 3, ∀ i < 8, findWrite 0 (o + 8 + 8 * t + i) T.mem = some (q t, i)) :
    ∀ t < 3, ∀ i < 8, d.dmem.get? (frameAt m (o + 8 * t + i)) = some (Sym.byteOf (v t) i) := by
  intro t ht i hi
  have h1 := hm.bytesAt_write h0 (o := o + 8 + 8 * t) (n := 8) (by omega) (hw t ht) i (by simpa using hi)
  rw [addr_add, Init.frag_at m (by omega), show o + 8 + 8 * t + i - 8 = o + 8 * t + i by omega] at h1
  rw [h1, ← hq t ht]
  simp

/-- A walk's memory is well formed: the frame region alone. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.wf (h1 : SiteAt s rt S σ sponge proof openings h ps m)
    (hS : 8 ≤ S) {env : Env} (hreg : env.regions = [(Fragment.fragBase m, s.frame + 8)])
    (hk : Kept m.dmem env.mem0) : env.WFRo := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;> rw [hreg] at hr'
  · match r, hr' with
    | 0, hr' => cases hr'; omega
  · match r, hr' with
    | 0, hr' => cases hr'; exact fun i hi => hk _ (h1.frame_some hS i hi)
  · rw [hreg] at hr''
    match r, r', hr', hr'' with
    | 0, 0, _, _ => exact absurd rfl hne

/-- A slot of the frame at a multiple of 16 is 16-byte aligned. -/
theorem align_slot (hal : (rspOf m).toNat % 16 = 0) (h8 : 8 ≤ (rspOf m).toNat) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) {o : Nat} (ho : o % 16 = 0) :
    ((alignFactAt 0 (o + 8) 16).1.eval env).toNat < (alignFactAt 0 (o + 8) 16).2 := by
  have hfb := Fragment.fragBase_toNat (m := m) h8
  show ((env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)) &&& BitVec.ofNat 64 (16 - 1)).toNat < 1
  rw [hb0, BitVec.ofInt_natCast, BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
    BitVec.toNat_ofNat, hfb]
  omega

/-- Word `t` of a scalar. -/
@[expose] def limbX (x : E) (t : Nat) : BitVec 64 := (x.limb (Fin.ofNat 3 t)).lane.toBitVec

omit [Kraken.Labels] in
theorem limbX_byte (x : E) : ∀ t < 3, ∀ i < 8, x.toBytes[8 * t + i]? = some (Sym.byteOf (limbX x t) i) :=
  fun t ht i hi => by
    have h := ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? x ht hi
    interval_cases t <;> exact h

/-- The ghosts of a fragment's cuts: 17 the frame region's base, 19 the `ProverState`'s address, 20 to 22 RBP, RBX, R12,
23 to 25 the scalar's words, 26 to 28 R13, R14, R15. -/
@[expose] def ghosts (m : MachineData) (x : E) (ps : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if j = 19 then ps else if j = 20 then reg m .rbp else
    if j = 21 then reg m .rbx else if j = 22 then reg m .r12 else if j = 26 then reg m .r13 else
      if j = 27 then reg m .r14 else if j = 28 then reg m .r15 else limbX x (j - 23)

/-- **The `ProverState`'s address in the frame**, at the region's offsets, is as at the start. -/
theorem _root_.ProverAsm.Contract.AddScalarSite.SiteAt.argPs_byte
    (hp : SiteAt s rt S σ sponge proof openings h ps m) (ok : s.Ok) {d : MachineData}
    (hs : SameOutside m.dmem d.dmem (Wr s S ps m)) {i : Nat} (hi : i < 8) :
    d.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 (s.psSlot + 8 + i)) = some (Sym.byteOf ps i) := by
  refine (hs _ fun hc => ?_).trans (slot_byte hp.argPs hi)
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := hp.geo
  have hle := ok.psSlot
  have hN := hp.slotN (o := s.psSlot + i) (by omega)
  rw [Init.frag_at m (by omega), show s.psSlot + 8 + i - 8 = s.psSlot + i by omega] at hc
  rcases hc with hc | hc | ⟨w, hw, hc⟩
  · exact apart_not a3 w1 w4 (hp.stk.mpr (by omega)) (InRange.mono hc (by decide))
  · omega
  · have := ok.off w hw
    omega

/-! ## `observe` -/

/-- **`observe`'s precondition** at its call. -/
theorem observe_pre (h1 : SiteAt s rt S σ sponge proof openings h ps m) (ok : s.Ok) (hSo : observeStack + 16 ≤ S)
    {o : Nat} (hsp : o + 24 ≤ s.frame) {d : MachineData} (hd : AtCall s S o sponge x ps m d) :
    ObservePre sponge x d := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hal := h1.align
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hsubN : (rspOf d - BitVec.ofNat 64 observeStack).toNat = (rspOf m).toNat - 352 := by
    rw [hd.rsp, hOS, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
    omega
  have hslotN := h1.slotN (o := o) (by omega)
  have hrc1 : RcAt d.dmem := by
    refine BytesAt.keep h1.rc hd.same fun i hi ha => ?_
    have hi' : i < rcSize := Init.length_rc ▸ hi
    have hin : InRange Statement.TranscriptTier.rcAddr rcSize _ := inRange_add _ hi'
    rcases ha.num ok with ha | ha
    · exact apart_not a5 w2 w4 hin (InRange.mono ha (by decide))
    · exact apart_not a1 w1 w2 (h1.stk.mpr (by omega)) hin
  refine ⟨hd.df, ⟨by rw [hd.rsp, hfb]; omega, by rw [hd.rsp, hfb]; omega, fun i hi => ?_⟩, hrc1,
    by rw [hd.rdi]; exact hd.fs, h1.ground, by rw [hd.rsi]; exact hd.xAt, ?_⟩
  · refine hd.kept _ ?_
    have h2 := h1.rtPre.1.2.2 (S - 352 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 352 + i) =
      rspOf d - BitVec.ofNat 64 observeStack + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by rw [n3]; omega), n3, toNat_add_ofNat _ _ (by rw [hsubN]; omega), hsubN]
        omega)] at h2
  · show Statement.TranscriptTier.Disjoint [(rspOf d - BitVec.ofNat 64 observeStack, observeStack + 8),
      (Statement.TranscriptTier.rcAddr, rcSize), (reg d .rdi, stateSize), (reg d .rsi, scalarSize)]
    rw [hd.rdi, hd.rsi]
    have hSS : stateSize = 240 := rfl
    have hXS : scalarSize = 24 := rfl
    have hRS : rcSize = 192 := rfl
    unfold Apart at a1 a3 a5
    unfold NoWrap at w2 w4
    rw [n3, sum_stk n1] at a1 a3
    generalize Statement.TranscriptTier.rcAddr = rc at w2 a1 a5 ⊢
    generalize rspOf d - BitVec.ofNat 64 observeStack = sb at hsubN ⊢
    refine disjoint4_iff.mpr ⟨⟨?_, w2, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | unfold NoWrap | unfold Apart) <;> omega

/-- **`observe`'s return.** -/
theorem observe_back (h1 : SiteAt s rt S σ sponge proof openings h ps m) (hSo : observeStack + 16 ≤ S)
    {o : Nat} {d0 d : MachineData} (hd : AtCall s S o sponge x ps m d0) (hsp : rspOf d = rspOf d0 + 8#64)
    (hq : ObservePost sponge x d0 d) : Back s S (observed sponge x) ps m d0 d := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hsubN : (rspOf d0 - BitVec.ofNat 64 observeStack).toNat = (rspOf m).toNat - 352 := by
    rw [hd.rsp, hOS, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
    omega
  obtain ⟨hfs2, hso, hsv, hdf2⟩ := hq
  rw [hd.rdi] at hfs2 hso
  have hscr : ∀ p, scratch d0 observeStack p → (rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat :=
    fun p h2 => by
      unfold scratch at h2
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at h2
      omega
  refine ⟨hdf2, ?_, fun r hr => hsv.1 r hr, fun p h2 => hsv.2 p (hd.kept p h2), (hd.same.trans hso).mono fun p h2 => ?_,
    hfs2, fun i hi => hso _ fun h2 => ?_⟩
  · rw [hsp, hd.rsp]
    exact BitVec.sub_add_cancel _ _
  · rcases h2 with h2 | h2 | h2
    · exact h2
    · exact .inl h2
    · exact .inr (.inl (hscr p h2))
  · have hN := h1.slotN hi
    rcases h2 with h2 | h2
    · exact apart_not a3 w1 w4 (h1.stk.mpr (by omega)) (InRange.mono h2 (by decide))
    · have := hscr _ h2
      omega

/-! ## `send` -/

/-- **`send`'s precondition** at its call: what the fragment writes before keeps what `send` needs. -/
theorem send_pre (hp : SiteAt s rt S σ sponge proof openings h ps m) (ok : s.Ok) (hS : 16 ≤ S) {d : MachineData}
    {sponge' : Sponge} (hd : AtCall s S s.spill sponge' x ps m d) :
    SendPre rt (S - 8) σ sponge' proof openings h x.toBytes d := by
  obtain ⟨hdf, hrsp, hrdi, hrsi, hk, hs, hfs, hx⟩ := hd
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := hp.geo
  have hal := hp.align
  have hsp := ok.writes _ ok.spill
  simp only at hsp
  obtain ⟨hstk, hinv, hla, hown, hgot, hoff⟩ := hp.rtPre
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hbase : rspOf d - BitVec.ofNat 64 (S - 8) = rspOf m - BitVec.ofNat 64 S := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb, n3]
    omega
  have hlen : S - 8 + 8 = S := by omega
  have hslotN := hp.slotN (o := s.spill) (by omega)
  -- the call's stack is a part of the fragment's
  have hsub : ∀ p, InRange (rspOf m - BitVec.ofNat 64 S) S p → scratchRet m S p := fun p hq =>
    InRange.mono hq (by omega)
  have hslotF : ∀ p, InRange (frameAt m s.spill) 24 p → InRange (rspOf m) s.frame p := fun p hq => by
    rw [inRange_iff (by rw [hslotN]; omega), hslotN] at hq
    rw [inRange_iff n2]
    omega
  have hSC : scalarSize = 24 := rfl
  refine ⟨⟨hdf, by rw [hrsp, hfb]; omega, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    NativeProver.Transcript.length_toBytes x, by rw [hrsi]; exact hx⟩
  · rw [hrsp, hfb]; omega
  · rw [hrsp, hfb]; omega
  · rw [hbase, hlen]
    exact fun i hi => hk _ (hstk.2.2 i (by omega))
  · exact rt.inv_frame σ _ _ hinv fun p hq => hs p fun hc => (hp.held ok hc).1 hq
  · exact LibcWitness.LiveApart.kept hla hk
  · intro p hq
    unfold scratchRet at hq
    rw [hbase, hlen] at hq
    exact hown p (hsub p hq)
  · exact LibcWitness.GotSlots.frame hgot fun l hl i hi => hs _ fun hc => (hp.held ok hc).2.1 l hl i hi rfl
  · intro l hl i hi hq
    unfold scratchRet at hq
    rw [hbase, hlen] at hq
    exact hoff l hl i hi (hsub _ hq)
  · rw [hrdi]
    refine ProverStateAt.keep_fs_rt hp.psAt hfs hs (fun p hq => ⟨(hp.held ok hq).2.2.2, ?_⟩) fun b hb => ?_
    · rintro ⟨b, hb, hin⟩
      exact (hp.held ok hq).2.2.1 b hb hin
    · exact blocks_live hp.psAt b hb
  · rw [hrdi, hrsi]
    have hstkR : stackRegion d (S - 8) = (rspOf m - BitVec.ofNat 64 S, S) := by
      unfold stackRegion
      rw [hbase, hlen]
    rw [hstkR]
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, forall_eq_or_imp]
    unfold Apart at a3 a4 ⊢
    have hpsd := hp.psAt.2.2.2.2.2.2
    have w1' : (rspOf m - BitVec.ofNat 64 S).toNat + (S + s.frame) ≤ 2 ^ 64 := w1
    rw [n3, sum_stk n1] at a3 w1'
    simp only [n3, sum_stk n1] at a4
    rw [n3]
    rw [hslotN]
    refine ⟨⟨?_, ?_, w4, w5⟩, ⟨?_, ?_, fun b hb => ?_⟩, ⟨?_, fun b hb => ?_⟩, fun b hb => a6 b hb, ?_⟩
    · unfold NoWrap; rw [n3]; omega
    · unfold NoWrap; rw [hslotN]; omega
    · left; omega
    · have hPS : psSize = 288 := rfl
      omega
    · have := a4 b hb
      omega
    · have hPS : psSize = 288 := rfl
      omega
    · have := a4 b hb
      omega
    · exact (List.pairwise_cons.mp hpsd.2).2
  · rw [hrdi, hrsi]
    rintro p ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.own p ⟨(ps, psSize), by simp, hin⟩
    · exact hp.own p ⟨(rspOf m, s.frame), by simp, hslotF p hin⟩
  · rw [hrdi]
    exact hp.gotPs

/-- **`send`'s return**: the fragment's exit, the callee-saved registers and the frame as at the call. -/
theorem send_post (h1 : SiteAt s rt S σ sponge proof openings h ps m) (ok : s.Ok) (hS : 16 ≤ S) {d0 d : MachineData}
    (hd : AtCall s S s.spill (observed sponge x) x ps m d0) (hr : ∀ r ∈ s.keep, reg d0 r = reg m r)
    (hsp : rspOf d = rspOf d0 + 8#64)
    (hq : SendPost rt (S - 8) σ (observed sponge x) proof openings h x.toBytes d0 d) :
    ∃ σ' pv, SitePost s rt S σ sponge proof openings h x ps m d σ' pv ∧
      (∀ r, calleeSaved r = true → reg d r = reg d0 r) ∧
      ∀ i < s.frame, d.dmem.get? (frameAt m i) = d0.dmem.get? (frameAt m i) := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hspl := ok.writes _ ok.spill
  simp only at hspl
  obtain ⟨σ', pv, ⟨hsv, hinv, hla, hso, hown, hgot, hth⟩, hps, hlive, hmoved, hno, -, hdf2⟩ := hq
  rw [hd.rdi] at hso hown hps hno
  have hnone : ∀ p, (d0.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hn => by
    cases hc : m.dmem.get? p with
    | none => rfl
    | some y =>
      have := hd.kept p (by rw [hc]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  have hbase : rspOf d0 - BitVec.ofNat 64 (S - 8) = rspOf m - BitVec.ofNat 64 S := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [Fragment.sub_toNat (by rw [hd.rsp, hfb]; omega), hd.rsp, hfb, n3]
    omega
  have hblk : ∀ p, InRegions (h.proof.block 1) p → ∃ b ∈ h.blocks, InRange b.1 b.2 p := fun p ⟨b, hb, hin⟩ =>
    ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩
  -- `send` changes no byte of the frame
  have hslots : ∀ i < s.frame, d.dmem.get? (frameAt m i) = d0.dmem.get? (frameAt m i) := fun i hi => by
    have hN := h1.slotN hi
    have hstk : InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) (frameAt m i) := h1.stk.mpr (by omega)
    refine hso _ fun h2 => ?_
    rcases h2 with h2 | h2 | (h2 | h2 | h2) | h2
    · exact h1.own _ ⟨(rspOf m, s.frame), by simp, inRange_add _ hi⟩ h2
    · unfold scratch at h2
      rw [hbase, inRange_iff (by rw [n3]; omega), n3] at h2
      omega
    · exact apart_not a3 w1 w4 hstk h2
    · obtain ⟨b, hb, hin⟩ := hblk _ h2
      exact apart_not (a4 b hb) w1 (w5 b hb) hstk hin
    · exact h2.elim
    · have h3 := h1.frame i hi
      have h4 : (m.dmem.get? (frameAt m i)).isNone := hnone _ h2
      rw [Option.isNone_iff_eq_none] at h4
      rw [show m.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (frameAt m i) from rfl, h4] at h3
      cases h3
  refine ⟨σ', pv, ⟨hdf2, ?_, fun r hk => (hsv.1 r (ok.keep r hk)).trans (hr r hk), hinv, hla, hgot, hth, fun p hp => ?_,
    hps, hlive, ?_, fun i hi => ?_, fun p h2 h3 => hsv.2 p h2 (hd.kept p h3), (hd.same.trans hso).mono fun p h2 => ?_⟩,
    fun r hr => hsv.1 r hr, hslots⟩
  · rw [hsp, hd.rsp]
    exact BitVec.sub_add_cancel _ _
  · rcases hown p hp with h2 | h2 | h2 | h2 | h2
    · exact .inl h2
    · exact .inr (.inl (hnone p h2))
    · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h2⟩)
    · exact .inr (.inr h2)
    · exact h2.elim
  · refine hmoved.imp_right fun h2 b hb i hi => ?_
    exact ((h2 b hb).2.2 i hi).1.imp_right (.imp_left (hnone _))
  · have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
    have h2 := hd.xAt i hi
    rw [Init.frame_add] at h2 ⊢
    exact (hslots _ (by omega)).trans h2
  · rcases h2 with (h2 | h2 | ⟨w, hw, h2⟩) | h2 | h2 | (h2 | h2 | h2) | h2
    · exact .inr (.inr (.inr (.inr (.inl (InRange.mono h2 (by decide))))))
    · refine .inr (.inr (.inl ?_))
      unfold scratch
      rw [inRange_iff (by rw [n3]; omega), n3]
      omega
    · refine .inr (.inr (.inr (.inl ⟨w, hw, ?_⟩)))
      have hle := ok.writes w hw
      have hN := h1.slotN (o := w.1) (by omega)
      rw [inRange_iff (by rw [hN]; omega), hN]
      exact h2
    · exact .inl h2
    · refine .inr (.inr (.inl ?_))
      unfold scratch at h2 ⊢
      rw [hbase] at h2
      exact InRange.mono h2 (by omega)
    · exact .inr (.inr (.inr (.inr (.inl h2))))
    · exact .inr (.inr (.inr (.inr (.inr h2))))
    · exact h2.elim
    · exact .inr (.inl (hnone p h2))

end

/-- **`send`'s contract with its callees placed**: `malloc`'s and `realloc`'s contracts are left. -/
theorem send_spec_placed [Host] {rt : Runtime} {S ks kr kf Sr : Nat}
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSr : Sr + 136 ≤ S) : SendSpec rt (S - 8) :=
  ProverAsm.Bus.X64.BalanceCallees.Send.send_spec hps
    (ProverAsm.Runtime.X64.ReserveFs.reserve_fs_spec hpr hpf hmal hre (Nat.le_refl _)) (by omega)

end

end ProverAsm.Transcript.X64Tier.ObserveSite
