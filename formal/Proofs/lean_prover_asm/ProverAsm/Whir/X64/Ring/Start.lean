module

public import ProverAsm.Whir.X64.Ring.Cuts
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Bus.X64.Kit
public import NativeProver.Transcript.Bytes
public import ProverAsm.Runtime.FragmentCall
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# The ring switch's start: `RingPre` is at the cut `c0`

At the fragment's start `m` (`openRingLoc`, directive 86), the machine is at `c0` (`start_at`), as a function
entered from `m` with `fsz = 8`: ghost 17, region 0's base, is RSP − 8, so that frame slot `o(%rsp)` is offset
`o + 8` of region 0. The ghosts (`startG`): below 18 the fixed ones (`fixedG`); 18 and 19 the GOT slots of
`malloc` and `memcpy`; 20 the claim (the frame word `104`), 21 to 25 its first five words; 28 the
`ProverState` (the frame word `280`), 29 to 32 its first four words.

The regions (`ringRegions`) are what `RingPre` states of them: the frame (`FragmentFrame`, its return slot from
the stack), the GOT slots (`GotSlots`), the claim and the sponge (`Regions`, apart from the frame by
`RegionsApart`). The outer memory `Out` is a parameter, apart from them.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Contract.Whir
open ProverAsm.Commit.X64.Keep (word_frameAt word_wordAt byteOf_digit)

@[expose] public section

/-! ## The regions -/

/-- The claim's address at the start: the frame word `104`. -/
def claimOf (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (frameWord m 104)

/-- The ghosts at the start `m`: the fixed ones, the GOT slots, the claim and its words, the `ProverState` and its
words. -/
def startG [Kraken.Labels] (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => gotAddr "malloc"
  | 19 => gotAddr "memcpy"
  | 20 => claimOf m
  | 21 => word m.dmem (claimOf m)
  | 22 => word m.dmem (off (claimOf m) 8)
  | 23 => word m.dmem (off (claimOf m) 16)
  | 24 => word m.dmem (off (claimOf m) 24)
  | 25 => word m.dmem (off (claimOf m) 32)
  | 28 => openRingLoc.ps m
  | 29 => word m.dmem (openRingLoc.ps m)
  | 30 => word m.dmem (off (openRingLoc.ps m) 8)
  | 31 => word m.dmem (off (openRingLoc.ps m) 16)
  | 32 => word m.dmem (off (openRingLoc.ps m) 24)
  | _ => 0

/-- The regions of the cuts up to the states' buffer, at the start `m`: the frame from RSP − 8, the GOT slots,
the claim, the sponge. -/
def ringRegions [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 8, 18016), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (claimOf m, 48),
    (openRingLoc.ps m, 240)]

theorem c0_regions [Kraken.Labels] (m : MachineData) : c0.regions (startG m) = ringRegions m := rfl

/-! ## Ranges -/

theorem apart_mono {a b : BitVec 64} {n n' k k' : Nat} (h : Apart a n b k) (hn : n' ≤ n) (hk : k' ≤ k) :
    Apart a n' b k' := by
  unfold Apart at h ⊢; omega

theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at h ⊢; omega

section
variable [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {S size : Nat}
  {rs ix : List (BitVec 64 × Nat)} {m : MachineData}

/-- **A region off the stack and apart from the frame's bytes above RSP is apart from the frame with its return
slot.** -/
theorem frame_apart (hF : FragmentFrame σ pool wp cell T sc S size rs m ix) (hstk : StackOk m S) (hS : 8 ≤ S)
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hoff : OffStack m S b n)
    (hap : RegionsApart [(rspOf m, size)] [(b, n)]) : Apart (rspOf m - BitVec.ofNat 64 8) (size + 8) b n := by
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := hF.2.1
  have hbn : b.toNat + n ≤ 2 ^ 64 := hoff.1
  have hap2 := hoff.2
  unfold Apart at hap2 ⊢
  rw [Fragment.sub_toNat hstk.1] at hap2
  rw [Fragment.sub_toNat hF.1]
  have hSr := hstk.1
  rcases hap2 with h | h
  · omega
  · refine .inl (Nat.le_of_not_lt fun hlt => hap b ⟨_, List.mem_singleton_self _, (inRange_iff hnw).mpr
      ⟨by omega, by omega⟩⟩ ⟨_, List.mem_singleton_self _, (inRange_iff hbn).mpr ⟨le_rfl, by omega⟩⟩)

end

/-! ## The start's facts -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tlsIndex : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat} {point sHat : List E} {m : MachineData}

/-- The claim at the start is the `RingSwitchOpen`'s. -/
theorem claimOf_eq (h : RingPre rt S σ T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m) :
    claimOf m = b.claims := by
  obtain ⟨⟨cap, -, h1, -⟩, -⟩ := h.2.2.2.2.2.2.2.1
  have hl := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hw : wordOf m.dmem (off (BitVec.ofNat 64 (frameWord m 18072)) 8) 8 = b.claims.toNat :=
    (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2
  show BitVec.ofNat 64 (frameWord m 104) = _
  rw [hl, hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- RBX at the start: the claims' count `1`. -/
theorem rbx_eq (h : RingPre rt S σ T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m) :
    reg m .rbx = BitVec.ofNat 64 1 := by
  obtain ⟨⟨cap, -, -, h2, -⟩, -⟩ := h.2.2.2.2.2.2.2.1
  have hl := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have hw := (ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2
  apply BitVec.eq_of_toNat_eq
  show (reg m .rbx).toNat = _
  rw [hl]
  exact hw

/-- **A region of the arguments, the results or the read-only data is off the stack** at the start. -/
theorem offStack_of_mem (h : RingPre rt S σ T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m)
    {r : BitVec 64 × Nat} (hr : r ∈ openRingLoc.regions b point sHat m ++ ringRodata) : OffStack m S r.1 r.2 :=
  (List.mem_append.mp hr).elim (fun hr => (h.2.2.2.2.2.2.2.2.2.2.2.1.1.1 r hr).1)
    fun hr => (h.2.2.2.2.2.2.2.2.2.2.2.1.2 r hr).1

end

/-- **Regions off the stack, none of the runtime's and mapped, hold no byte of the runtime's, of the stack below
the return slot, or unmapped**: `Fragment.regionsOff_regions` without the regions' pairwise apartness, for
read-only data whose tables the linker may merge. -/
theorem regionsOff_offStack {σ0 : RtState} {S : Nat} {m0 : MachineData} {R : List (BitVec 64 × Nat)}
    (hstk : StackOk m0 S) (hoff : ∀ r ∈ R, OffStack m0 S r.1 r.2)
    (hno : ∀ r ∈ R, ∀ i < r.2, ¬ σ0.own (r.1 + BitVec.ofNat 64 i))
    (hmap : ∀ r ∈ R, Mapped m0.dmem r.1 r.2) : Fragment.RegionsOff σ0 S m0 R := fun p ⟨r, hr, hin⟩ => by
  obtain ⟨hnw, hap⟩ := hoff r hr
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
  refine ⟨hno r hr i hi, hmap r hr i hi, fun hb => ?_⟩
  have hsub := Fragment.sub_toNat hstk.1
  have hl := (rspOf m0).isLt
  have hS0 := hstk.1
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
  rw [inRange_iff hnw] at hin
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-! ## The start -/

section
variable [Host]

theorem c0_env_regions (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG m) d).regions = ringRegions m := rfl

/-- **The fragment's start is at `c0`**: from `RingPre` at `openRingLoc` (with at least 8 bytes of stack, the
return slot below RSP), at directive 86 of code placed at `k`, as a function entered from `m` with `fsz = 8`,
the ghosts `startG m`, an outer memory `Out` apart from the cut's regions, any heap part `H` and facts `P` that
hold at the start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tlsIndex : BitVec 64}
    {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat} {point sHat : List E} {m : MachineData}
    {k : Nat} (h : RingPre rt S σ T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m)
    (hS : 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (ringRegions m) p) (hP : P (startG m) m) :
    At2 k m 8 Out H c0 P (startG m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  have hcl := claimOf_eq h
  have hrbx := rbx_eq h
  obtain ⟨hRt, -, -, -, -, -, hst, hring, hlen, -, -, ⟨⟨hreg, hpw⟩, -⟩, hF, hap, -⟩ := h
  obtain ⟨hstk, -, -, -, ⟨hgot, -, -⟩, -⟩ := hRt
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 18016 := hF.mapped hstk hS
  have hmap : Mapped m.dmem (rspOf m) 18008 := hF.2.2.1
  have hnw : (rspOf m).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  have hfn : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := Fragment.sub_toNat hF.1
  -- the arguments: the sponge and the claim, apart from the frame and from each other
  have hargs : ∀ r ∈ openRingLoc.args b point sHat m, r ∈ openRingLoc.regions b point sHat m :=
    fun r hr => List.mem_append_left _ hr
  have hpsA : (openRingLoc.ps m, proverStateBytes) ∈ openRingLoc.args b point sHat m := by
    simp [RingLoc.args]
  have hcmA : (b.claims, ringClaimBytes) ∈ openRingLoc.args b point sHat m := by
    simp [RingLoc.args]
  have hfrA : ∀ r ∈ openRingLoc.args b point sHat m, 0 < r.2 →
      Apart (rspOf m - BitVec.ofNat 64 8) (18008 + 8) r.1 r.2 := fun r hr hn =>
    frame_apart hF hstk hS hn (hreg r (hargs r hr)).1 fun p h1 h2 => hap p h1 (by
      obtain ⟨_, hx, hin⟩ := h2
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨_, List.mem_append_left _ hr, hin⟩)
  have hpsc : Apart (openRingLoc.ps m) proverStateBytes b.claims ringClaimBytes :=
    List.pairwise_iff_getElem.mp hpw 0 2 (by simp [RingLoc.regions, RingLoc.args])
      (by simp [RingLoc.regions, RingLoc.args]) (by decide)
  have hfps : Apart (rspOf m - BitVec.ofNat 64 8) 18016 (openRingLoc.ps m) 240 :=
    apart_mono (hfrA _ hpsA (show 0 < proverStateBytes by decide)) (Nat.le_refl _)
      (show 240 ≤ proverStateBytes by decide)
  have hfcl : Apart (rspOf m - BitVec.ofNat 64 8) 18016 b.claims 48 := hfrA _ hcmA (show 0 < ringClaimBytes by decide)
  have hpscl : Apart (openRingLoc.ps m) 240 b.claims 48 := apart_mono hpsc (show 240 ≤ proverStateBytes by decide)
      (Nat.le_refl _)
  have hpsnw : NoWrap (openRingLoc.ps m) 240 := by
    have := (hreg _ (hargs _ hpsA)).1.1
    unfold NoWrap at this ⊢
    simp only [proverStateBytes] at this
    omega
  have hclnw : NoWrap b.claims 48 := (hreg _ (hargs _ hcmA)).1.1
  -- the GOT slots
  have hg : ∀ l ∈ (["malloc", "memcpy"] : List Label),
      WordAt m.dmem (gotAddr l) 8 (Kraken.Labels.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
        Apart (rspOf m - BitVec.ofNat 64 8) 18016 (gotAddr l) 8 ∧ Apart (openRingLoc.ps m) 240 (gotAddr l) 8 :=
    fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hr : l ∈ runtimeSyms := by rcases hl with rfl | rfl <;> simp [runtimeSyms]
    obtain ⟨hw, hnwl, -⟩ := hgot l hr
    refine ⟨hw, hnwl, Fragment.apart_of_disjoint (by decide) (by decide) (by unfold NoWrap; omega) hnwl
      fun p h1 h2 => ?_, Fragment.apart_of_disjoint (by decide) (by decide) hpsnw hnwl fun p h1 h2 => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwl h2
      exact hF.gotApart l hr i hi h1
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwl h2
      exact (hreg _ (hargs _ hpsA)).2.2 l hr i hi (Nat.lt_of_lt_of_le h1 (show 240 ≤ proverStateBytes by decide))
  -- the claim's six words: its two `Vec`s
  obtain ⟨-, -, ⟨⟨cap, h0, h1, h2, -⟩, -⟩, ⟨⟨cap', h3, h4, h5, -⟩, -⟩⟩ := hring
  rw [hlen] at h5
  have e8 : off (off b.claims 24) 8 = off b.claims 32 := by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e16 : off (off b.claims 24) 16 = off b.claims 40 := by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e8] at h4
  rw [e16] at h5
  rw [← hcl] at h0 h1 h2 h3 h4 h5 hfcl hpscl hclnw
  have hu : ∀ (o n : Nat), UsizeAt m.dmem (off (claimOf m) o) n → ∀ i < 8,
      m.dmem.get? (claimOf m + BitVec.ofNat 64 (o + i)) = some (byteOf (word m.dmem (off (claimOf m) o)) i) :=
    fun o n hn i hi => by
    rw [ProverAsm.Bus.X64.word_of_usizeAt hn, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ProverAsm.Bus.X64.bytes_of_usizeAt hn i hi
  have hu0 : ∀ i < 8, m.dmem.get? (claimOf m + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (word m.dmem (claimOf m)) i) := fun i hi => by
    rw [Nat.zero_add, ProverAsm.Bus.X64.word_of_usizeAt h0]
    exact ProverAsm.Bus.X64.bytes_of_usizeAt h0 i hi
  have hu40 : ∀ i < 8, m.dmem.get? (claimOf m + BitVec.ofNat 64 (40 + i)) = some (byteOf (BitVec.ofNat 64 64) i) :=
    fun i hi => by
    rw [hu 40 64 h5 i hi, ProverAsm.Bus.X64.word_of_usizeAt h5]
  have hcmap : Mapped m.dmem (claimOf m) 48 := by
    have hall : ∀ k < 6, ∀ j < 8, (m.dmem.get? (claimOf m + BitVec.ofNat 64 (8 * k + j))).isSome := by
      intro k hk j hj
      match k, hk with
      | 0, _ => rw [hu0 j hj]; rfl
      | 1, _ => rw [hu 8 _ h1 j hj]; rfl
      | 2, _ => rw [hu 16 _ h2 j hj]; rfl
      | 3, _ => rw [hu 24 _ h3 j hj]; rfl
      | 4, _ => rw [hu 32 _ h4 j hj]; rfl
      | 5, _ => rw [hu40 j hj]; rfl
    intro i hi
    have := hall (i / 8) (by omega) (i % 8) (by omega)
    rwa [show 8 * (i / 8) + i % 8 = i by omega] at this
  -- the sponge's bytes
  have hpsmap : Mapped m.dmem (openRingLoc.ps m) 240 := by
    obtain ⟨bs, hbs, hby⟩ := hst
    have hl : bs.length = 240 := NativeProver.Transcript.length_stateBytes hbs
    exact fun i hi => by rw [hby i (by omega)]; rfl
  have hpw8 : ∀ o, o + 8 ≤ 240 → ∀ i < 8, m.dmem.get? (openRingLoc.ps m + BitVec.ofNat 64 (o + i)) =
      some (byteOf (word m.dmem (off (openRingLoc.ps m) o)) i) := fun o ho i hi => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact get?_of_word (hpsmap.shift (o := o) (n' := 8) ho) hi
  -- the regions
  have hreg5 : ∀ (r : Nat) (a : BitVec 64) (n : Nat), (ringRegions m)[r]? = some (a, n) →
      (r = 0 ∧ a = rspOf m - BitVec.ofNat 64 8 ∧ n = 18016) ∨ (r = 3 ∧ a = claimOf m ∧ n = 48) ∨
        (r = 4 ∧ a = openRingLoc.ps m ∧ n = 240) ∨
        ((r = 1 ∨ r = 2) ∧ ∃ l ∈ (["malloc", "memcpy"] : List Label), a = gotAddr l ∧ n = 8) := by
    intro r a n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inr (.inr ⟨.inl rfl, "malloc", by simp, rfl, rfl⟩))
    | 2, hr => cases hr; exact .inr (.inr (.inr ⟨.inr rfl, "memcpy", by simp, rfl, rfl⟩))
    | 3, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 4, hr => cases hr; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    | _ + 5, hr => cases hr
  have hwf : (c0.envAt k (startG m) m).WFRo := by
    refine ⟨fun r a n hr => ?_, fun r a n hr i hi => ?_, fun r r' a a' n n' hro hne hr hr' => ?_⟩
    · rw [c0_env_regions] at hr
      rcases hreg5 r a n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
      · rw [hfn]; omega
      · exact hclnw
      · exact hpsnw
      · exact (hg l hl).2.1
    · rw [c0_env_regions] at hr
      rcases hreg5 r a n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
      · exact hfm i hi
      · exact hcmap i hi
      · exact hpsmap i hi
      · exact (hg l hl).1.1 i hi
    · rw [c0_env_regions] at hr hr'
      have hro : r ∉ [1, 2, 3] := hro
      rcases hreg5 r a n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h12, -⟩
      · rcases hreg5 r' a' n' hr' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
        · exact absurd rfl hne
        · exact hfcl
        · exact hfps
        · exact (hg l hl).2.2.1
      · exact absurd (by simp) hro
      · rcases hreg5 r' a' n' hr' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, l, hl, rfl, rfl⟩
        · exact apart_symm hfps
        · exact hpscl
        · exact absurd rfl hne
        · exact (hg l hl).2.2.2
      · exact absurd (by rcases h12 with rfl | rfl <;> simp) hro
  have hb0 : (c0.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := rfl
  -- a live-in frame word's bytes
  have hin : ∀ o, o + 8 ≤ 18008 → ∀ i < 8, m.dmem.get? ((c0.envAt k (startG m) m).base 0 +
      BitVec.ofNat 64 (o + 8 + i)) = some (byteOf (BitVec.ofNat 64 (frameWord m o)) i) := fun o ho i hi => by
    have hm8 := hmap.shift (o := o) (n' := 8) ho
    rw [hb0, Fragment.fragBase_add m (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, get?_of_word hm8 hi]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show _ = wordOf m.dmem (rspOf m + BitVec.ofNat 64 o) 8 % 2 ^ 64
    rw [(word_wordAt hm8).2, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hptr : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a => by
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- a GOT slot's bytes
  have hslot : ∀ l ∈ (["malloc", "memcpy"] : List Label), ∀ i < 8,
      m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
    rw [Nat.zero_add, (hg l hl).1.byte hi, byteOf_digit]
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => ?_)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq),
    Kept.refl _, SameOutside.refl _ _, fun r a n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show rspOf m = (c0.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact hrbx
    · exact (hfix.regs .r13).symm
    · exact (hfix.regs .r14).symm
  · simp only [c0, fixedW, groundW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact hslot "malloc" (by simp) i hi
    · exact hslot "memcpy" (by simp) i hi
    · exact hu0 i hi
    · exact hu 8 _ h1 i hi
    · exact hu 16 _ h2 i hi
    · exact hu 24 _ h3 i hi
    · exact hu 32 _ h4 i hi
    · exact hu40 i hi
    · show _ = some (byteOf (claimOf m + BitVec.ofInt 64 0) i)
      rw [hptr]
      exact hin 104 (by omega) i hi
    · show _ = some (byteOf (openRingLoc.ps m + BitVec.ofInt 64 0) i)
      rw [hptr]
      exact hin 280 (by omega) i hi
    · show _ = some (byteOf (word m.dmem (openRingLoc.ps m)) i)
      rw [Nat.zero_add]
      exact get?_of_word (fun j hj => hpsmap j (by omega)) hi
    · exact hpw8 8 (by omega) i hi
    · exact hpw8 16 (by omega) i hi
    · exact hpw8 24 (by omega) i hi
  · simp only [c0, labs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · rw [c0_regions] at hr
    have hn : n ≤ 18016 := by
      rcases hreg5 r a n hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> omega
    exact hOut _ hO ⟨(a, n), List.mem_of_getElem? hr, inRange_add (a := a) hi⟩


/-- **The start's regions are off the callees' footprint** (`RegionsOff`): the frame, the GOT slots, the claim
and the sponge's first 240 bytes, mapped at the start by `start_at`'s cut. -/
theorem ring_off {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tlsIndex : BitVec 64}
    {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat} {point sHat : List E} {m : MachineData}
    {k : Nat} (h : RingPre rt S σ T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m)
    (hS : 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {pc : Int64}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m 8 Out H c0 P (startG m) ⟨m, pc⟩ rel) : Fragment.RegionsOff σ S m
    (ringRegions m) := by
  have hcl := claimOf_eq h
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, hF, -⟩ := h
  have hmap : ∀ r a n, (ringRegions m)[r]? = some (a, n) → Mapped m.dmem a n := fun r a n hr i hi =>
    hA.wf.mapped r a n (by rw [c0_env_regions]; exact hr) i hi
  have hps : (openRingLoc.ps m, proverStateBytes) ∈ openRingLoc.regions b point sHat m := by
    simp [RingLoc.regions, RingLoc.args]
  have hcm : (b.claims, ringClaimBytes) ∈ openRingLoc.regions b point sHat m := by
    simp [RingLoc.regions, RingLoc.args]
  have e : ringRegions m = [(Fragment.fragBase m, 18008 + 8)] ++ [(gotAddr "malloc", 8)] ++
      [(gotAddr "memcpy", 8)] ++ [(claimOf m, 48)] ++ [(openRingLoc.ps m, 240)] := rfl
  rw [e]
  refine ((((Fragment.regionsOff_frame hF hRt.1 hS).append
    (Fragment.regionsOff_got hRt (by simp [runtimeSyms]))).append
    (Fragment.regionsOff_got hRt (by simp [runtimeSyms]))).append ?_).append
    (Fragment.regionsOff_sub hRt.1 hreg hps (show 240 ≤ proverStateBytes by decide) (hmap 4 _ _ rfl))
  have := Fragment.regionsOff_sub hRt.1 hreg hcm (Nat.le_refl _) (by rw [← hcl]; exact hmap 3 _ _ rfl)
  rwa [← hcl] at this

end

end

end ProverAsm.Whir.X64.Ring
