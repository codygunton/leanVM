module

public import ProverAsm.Whir.Open.Checks.Walks
import all ProverAsm.Whir.Open.Checks.Walks
public import ProverAsm.Whir.Open.Entry
public import ProverAsm.Whir.Open.Walk
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Model.Whir.StackOpen.SpecWeight
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The opening's checks (x86-64)

`checks`: from the entry of `open_batch_mixed_whir_stacked` with `OpenPre` the run comes to directive 86 with `AtRing`. The stretch allocates nothing and has no other end: none of the code's checks fails.

- The ring claim's block starts at a multiple of its size and ends in the stack (`blockOff`), and so does the block of each other claim (`Sliced`).
- The claims are at most `maxStackedClaims`, which is a premise here.
-/

namespace ProverAsm.Whir.Open.Checks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-! ## The tests -/

public section

theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x

theorem add_lit (x y : Nat) : BinOp.add.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x + y) := by
  show ext .W64 (low .W64 _ + low .W64 _) = _
  rw [ext64, low64, low64, BitVec.ofNat_add]

theorem mul_lit (x y : Nat) : BinOp.mul.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y) := by
  show ext .W64 (low .W64 _ * low .W64 _) = _
  rw [ext64, low64, low64, BitVec.ofNat_mul]

theorem nat64 {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.ult.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  show (low .W64 _).ult (low .W64 _) = _
  rw [low64, low64, BitVec.ult, nat64 hx, nat64 hy]

theorem eq_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  show (low .W64 _ == low .W64 _) = _
  rw [low64, low64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, nat64 hx, nat64 hy]

/-- The code's shift count of a size below 64, and the size. -/
theorem count_lit : ∀ v : Fin 64, BinOp.and.apply .W32 (BitVec.ofNat 64 v.val) (BitVec.ofNat 64 63) = BitVec.ofNat 64 v.val ∧
    BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v.val) = BitVec.ofNat 64 (2 ^ v.val) ∧
    UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 v.val)) = BitVec.ofNat 64 v.val := by decide +kernel

/-- A multiple of `2^v` has no low `v` bits. -/
theorem bzhi_lit {x v : Nat} (hx : x < 2 ^ 64) (hv : v < 64) (h : 2 ^ v ∣ x) : BinOp.bzhi.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 v) = BitVec.ofNat 64 0 := by
  have h8 : (low .W8 (BitVec.ofNat 64 v)).toNat = v := by
    show (BitVec.setWidth 8 _).toNat = v
    rw [BitVec.toNat_setWidth, nat64 (by omega), Nat.mod_eq_of_lt (by omega)]
  show ext .W64 (((low .W64 _).setWidth (low .W8 _).toNat).setWidth 64) = _
  rw [ext64, low64, h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, nat64 hx, Nat.mod_eq_zero_of_dvd h]
  rfl

end

/-! ## What the entry gives -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData}

omit [Kraken.Labels] in
theorem ladder_mu {μ ρ : Nat} {ls : List Whir.Level} (h : Whir.ladder μ ρ = some ls) : 16 ≤ μ ∧ μ ≤ 30 := by
  unfold Whir.ladder at h
  split at h
  · rename_i hadm
    exact ⟨hadm.1, hadm.2.1⟩
  · cases h

omit [Kraken.Labels] in
/-- A block at a multiple of its size in the stack ends in it. -/
theorem block_fits (μ v i : Nat) (h : v ≤ μ) : blockOff μ v i + 2 ^ v ≤ 2 ^ μ := by
  have h1 := Model.Whir.StackOpen.blockOff_lt μ v i h
  obtain ⟨c, hc⟩ := Model.Whir.StackOpen.blockOff_dvd μ v i
  obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 h
  rw [hc, hd] at h1 ⊢
  have := Nat.lt_of_mul_lt_mul_left h1
  calc 2 ^ v * c + 2 ^ v = 2 ^ v * (c + 1) := (Nat.mul_succ _ _).symm
    _ ≤ 2 ^ v * d := Nat.mul_le_mul_left _ this

omit [Kraken.Labels] in
/-- **A claim's block** is in the stack, at most the whole of it. -/
theorem claim_fits {μ : Nat} {d : ClaimDesc} (h : Sliced μ d) : (pointOf μ d).lowPoint.length ≤ μ ∧ (pointOf μ d).offset + 2 ^ (pointOf μ d).lowPoint.length ≤ 2 ^ μ := by
  cases d with
  | column layout c =>
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨h1.trans_le h2, ?_⟩
    show blockOff μ _ _ + 2 ^ c.point.length ≤ _
    rw [h1]
    exact block_fits _ _ _ h2
  | ood z v =>
    have h1 : z.length = μ := h
    exact ⟨h1.le, by show 0 + 2 ^ z.length ≤ _; rw [h1, Nat.zero_add]⟩
  | ring => exact h.elim

omit [Kraken.Labels] in
theorem mapped_words {d : DataMem} {p : BitVec 64} {n : Nat} (h : ∀ j < n, Mapped d (off p (8 * j)) 8) : Mapped d p (8 * n) := fun i hi ↦ by
  have := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

omit [Kraken.Labels] in
theorem usize_mapped {d : DataMem} {p : BitVec 64} {n : Nat} (h : UsizeAt d p n) : Mapped d p 8 := (wordAt_of_usizeAt h).1

omit [Kraken.Labels] in
theorem vec_mapped {d : DataMem} {p q : BitVec 64} {n j : Nat} (h : VecAt d p q n) (hj : j < 3) : Mapped d (off p (8 * j)) 8 := by
  obtain ⟨c, h0, h1, h2, -⟩ := h
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · have := usize_mapped h0
    rwa [show off p (8 * 0) = p from BitVec.add_zero p]
  · exact usize_mapped h1
  · exact usize_mapped h2

/-- **A region of the arguments**, for a template. -/
theorem seen_of (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) {r : BitVec 64 × Nat} (hr : r ∈ a.regions) (hp : 0 < r.2)
    (hm : Mapped m0.dmem r.1 r.2) : Seen S m0 16 m0.dmem r := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := hE
  have h := (hreg.1 r (List.mem_append_left _ (List.mem_append_left _ hr))).1
  exact ⟨hp, h.1, hm, fun q hq ↦ Fragment.not_scratchRet_of_offStack hrt.1 h hq, fun i hi hq ↦
    (hI.arg.2 _ (inRange_lt' hi)).2.2.1 ⟨r, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)), hq⟩⟩

/-- The regions that the entry's template reads: the stack's `Vec`, the `RingSwitchOpen`, the ring claim. -/
public theorem entry_regs (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) :
    (∀ r ∈ [(a.stackVec, 24), (a.ring, 32), (a.ringBufs.claims, 48)], Seen S m0 16 m0.dmem r) ∧
      [(a.stackVec, 24), (a.ring, 32), (a.ringBufs.claims, 48)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hE' := hE
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hr1, hr2, hr3, hr4⟩, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := hE'
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact seen_of hE hI (by simp [OpenArgs.regions]) (Nat.zero_lt_succ _) (mapped_words (n := 3) fun j hj ↦ vec_mapped hsv.1 hj)
    · refine seen_of hE hI (by simp [OpenArgs.regions]) (Nat.zero_lt_succ _) (mapped_words (n := 4) fun j hj ↦ ?_)
      by_cases h : j < 3
      · exact vec_mapped hr1 h
      · obtain rfl : j = 3 := by omega
        exact usize_mapped hr2
    · refine seen_of hE hI (by simp [OpenArgs.regions]) (Nat.zero_lt_succ _) (mapped_words (n := 6) fun j hj ↦ ?_)
      by_cases h : j < 3
      · exact vec_mapped hr3.1 h
      · have := vec_mapped hr4.1 (j := j - 3) (by omega)
        rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 * (j - 3) = 8 * j by omega] at this
  · have h := hreg.2
    rw [List.append_assoc] at h
    refine ((List.pairwise_append.mp h).1).sublist ?_
    unfold OpenArgs.regions
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact .cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))))

end

/-! ## The cuts -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k : Nat}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The words that the code stores before the loop, and the stack arguments. -/
def startWords (a : OpenArgs) : List (Nat × Nat) :=
  [(216, 1), (256, a.data.toNat), (280, a.ps.toNat), (336, a.config.toNat), (18064, a.rest.length), (18072, a.ring.toNat)]

/-- The size of the ring claim's block. -/
def ringSize (a : OpenArgs) : Nat := 2 ^ (a.layout.placement qkeccak).variableCount

/-- **The loop's head with `j` claims done.** -/
structure Head (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ sc.lines (a.owned ++ a.psBufs.blocks) m
  same : SameOutside m0.dmem m.dmem (scratch m0 S)
  words : ∀ w ∈ startWords a, OfrWord m0 w.1 w.2 m
  rsi : reg m .rsi = BitVec.ofNat 64 a.μ
  rax : reg m .rax = BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a)
  rcx : reg m .rcx = BitVec.ofNat 64 (2 ^ a.μ)
  r12 : reg m .r12 = BitVec.ofNat 64 (ringBlock a.μ a.layout)
  r14 : reg m .r14 = a.ringBufs.claims
  r15 : reg m .r15 = a.stackVec
  rbx : reg m .rbx = a.claims
  r8 : reg m .r8 = BitVec.ofNat 64 1
  r9 : reg m .r9 = off a.claims (56 * j)
  r11 : reg m .r11 = BitVec.ofNat 64 (56 * (a.rest.length - j))

omit [Host] in
/-- An offset past the return address. -/
theorem slot_up {F : Nat} (x : Nat) : slot m0 F (F + x) = off (rspOf m0) x := by
  unfold slot off
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

omit [Host] in
theorem ptr0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

/-- The bounds of the ring claim's block and of the stack. -/
theorem ring_bounds (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : 16 ≤ a.μ ∧ a.μ ≤ 30 ∧ a.point.length = (a.layout.placement qkeccak).variableCount ∧
    (a.layout.placement qkeccak).variableCount ≤ 30 ∧ ringBlock a.μ a.layout + ringSize a ≤ 2 ^ a.μ ∧ 2 ^ a.μ ≤ 2 ^ 30 ∧ ringSize a ∣ ringBlock a.μ a.layout := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpt, hv, -⟩ := hE
  obtain ⟨h1, h2⟩ := ladder_mu hl
  exact ⟨h1, h2, hpt, hv.trans h2, block_fits _ _ _ hv, Nat.pow_le_pow_right (by decide) h2, Model.Whir.StackOpen.blockOff_dvd _ _ _⟩

/-- The ring claim's point has at most 30 coordinates. -/
public theorem ring_width (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : a.point.length = (a.layout.placement qkeccak).variableCount ∧ (a.layout.placement qkeccak).variableCount ≤ 30 :=
  let ⟨_, _, h1, h2, _⟩ := ring_bounds hE
  ⟨h1, h2⟩

/-- The stack's buffer ends before `2^64`: it is a live block. -/
theorem buf_end (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : a.stackBuf.toNat + 8 * a.stack.length < 2 ^ 64 := by
  have hp := (ring_bounds hE).1
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, ⟨⟨cap, hc, -, -, hle, -⟩, -⟩, hl, h1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, htk, -⟩ := hE
  have hw : wordOf m0.dmem a.stackVec 8 = cap := (wordAt_of_usizeAt hc).2
  have hpos : 0 < a.stack.length := by
    rw [hl]
    exact Nat.mul_pos h1 (Nat.two_pow_pos _)
  have hb : (a.stackBuf, 8 * cap) ∈ a.taken m0.dmem := List.mem_filter.mpr ⟨List.mem_append_left _ (by rw [hw]; exact List.mem_cons_self), decide_eq_true (by show 0 < 8 * cap; omega)⟩
  have := (hrt.2.2.1.2.2 _ (hlo _ (htk _ hb))).2.2.2.2.2
  simp only at this
  omega

/-- The values of the entry's ghosts. -/
def valsE (a : OpenArgs) (m0 : MachineData) : List (BitVec 64) :=
  [a.ps, BitVec.ofNat 64 a.μ, a.stackVec, a.data, a.config, a.claims, reg m0 .rbx, reg m0 .rbp, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, BitVec.ofNat 64 a.rest.length, a.ring,
    a.ringBufs.claims, BitVec.ofNat 64 (ringBlock a.μ a.layout), BitVec.ofNat 64 a.point.length]

/-- **From the entry to the loop.** -/
theorem to_head (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S)
    (hn : a.rest.length < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 45) ∧ Head rt S σ T pool wp tb cell sc a m0 0 st.data) ⟨m0, Host.addrOf k⟩ := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨hr, hpw⟩ := entry_regs hE hI
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ring_bounds hE
  obtain ⟨hrt, -, h16, hdf, -, -, hdi, -, hsi, -, hdx, hsv, -, -, -, hcx, -, h8, -, h9, hs1, -, -, hs2, ⟨hr1, hr2, hr3, hr4⟩, -, -, -, -, -, hmap, -, -, -, ⟨hreg, -⟩, -⟩ := hE
  have hsi : reg m0 .rsi = BitVec.ofNat 64 a.μ := by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw : ∀ {o v : Nat} {x : BitVec 64}, UsizeAt m0.dmem (off x o) v → WordAt m0.dmem (x + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v).toNat := fun h ↦ by
    rw [nat64 h.1]; exact wordAt_of_usizeAt h
  have ha1 : WordAt m0.dmem (slot m0 openFrame 18064) 8 (BitVec.ofNat 64 a.rest.length).toNat := by
    rw [nat64 (by omega), show (18064 : Nat) = openFrame + 8 from rfl, slot_up]
    exact ⟨fun i hi ↦ hmap i (by omega), hs1⟩
  have ha2 : WordAt m0.dmem (slot m0 openFrame 18072) 8 a.ring.toNat := by
    rw [show (18072 : Nat) = openFrame + 16 from rfl, slot_up]
    refine ⟨fun i hi ↦ ?_, hs2⟩
    have := hmap (8 + i) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (8 + i) = 16 + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hc := count_lit ⟨a.point.length, by omega⟩
  have hc' := count_lit ⟨a.μ, by omega⟩
  simp only at hc hc'
  -- The end of the ring claim's block, as the code computes it.
  have hend : BinOp.add.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BinOp.and.apply .W32 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 63))) =
      BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a) := by
    rw [hc.1, hc.2.1, add_lit, b3]
    rfl
  have hfm := frameReg_map0 H hAr hS
  have hrs : atE.regions (ghosts m0 openFrame (valsE a m0)) = frameReg m0 openFrame 16 :: [(a.stackVec, 24), (a.ring, 32), (a.ringBufs.claims, 48)] := rfl
  refine tmpl_walk (s0 := ⟨m0, Host.addrOf k⟩) H hAr hS hfm hp wE ⟨rfl, rfl, rfl⟩ hrs hr hpw rfl (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ by cases hp') ⟨trivial, trivial, trivial, trivial⟩ (.refl _)
    ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofNat 64 18064
      rw [BitVec.sub_add_cancel]
    · exact hdi
    · exact hsi
    · exact hdx.trans (ptr0 _).symm
    · exact hcx
    · exact h8
    · exact h9
    all_goals rfl
  · simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fr_word (n := 16) ha1⟩
    · refine ⟨rfl, fr_word (n := 16) ?_⟩
      show ProverAsm.Runtime.WordAt _ _ 8 (a.ring + BitVec.ofInt 64 0).toNat
      rw [ptr0]
      exact ha2
    · refine ⟨rfl, ?_⟩
      show ProverAsm.Runtime.WordAt _ (a.ring + BitVec.ofNat 64 8) 8 (a.ringBufs.claims + BitVec.ofInt 64 0).toNat
      obtain ⟨_, -, h, -⟩ := hr1
      rw [ptr0]
      exact wordAt_of_usizeAt h
    · obtain ⟨_, -, -, h, -⟩ := hr1
      exact ⟨rfl, hw h⟩
    · exact ⟨rfl, hw hr2⟩
    · obtain ⟨_, -, -, h, -⟩ := hr3.1
      exact ⟨rfl, hw h⟩
  · -- The block starts at a multiple of its size.
    exfalso
    have h : (!CmpOp.eq.apply .W64 (BinOp.bzhi.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BinOp.and.apply .W32 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 0)) =
      true := hl.2.1.1
    rw [hc.1, bzhi_lit (by omega) (by omega) (by rw [b3]; exact b7), eq_lit (by decide) (by decide)] at h
    exact absurd h (by decide)
  · -- It ends in the stack.
    exfalso
    have h : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BinOp.and.apply .W32 (BitVec.ofNat 64 a.point.length)
        (BitVec.ofNat 64 63)))) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 a.μ)) &&
      !CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BinOp.and.apply .W32 (BitVec.ofNat 64 a.point.length)
        (BitVec.ofNat 64 63)))) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 a.μ))) = true := hl.2.1.1
    rw [hend, hc'.2.1, ult_lit (by omega) (by omega), eq_lit (by omega) (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · have hwf := tmpl_wf (k := k) (st := ⟨m0, Host.addrOf k⟩) H hAr hS hfm hrs hr hpw
    have h1 := H.rsp
    have hlim : writesWithin wE.S2 [(0, 8, 18064)] = true := by decide +kernel
    have hsame : SameOutside m0.dmem st'.data.dmem (scratch m0 S) := (hl.1.sameOutside_within hwf hlim).mono fun q ⟨p, hp', b, n, hb, h3, h4⟩ ↦ by
      rw [List.mem_singleton] at hp'
      subst hp'
      have hb : some (frameReg m0 openFrame 16) = some (b, n) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h5 := H.sub (n := openFrame + 8) hS
      simp only [openFrame] at h3 h4 h5 hS
      exact H.stk.mpr (by omega)
    have word : ∀ {o : Nat} {v : Sym}, hasWord atE wE.S2 0 (o + 8) v = true → WordAt st'.data.dmem (slot m0 openFrame o) 8 (v.eval (atE.envAt k (ghosts m0 openFrame (valsE a m0)) m0)).toNat := fun h ↦
      tmpl_word (st := ⟨m0, Host.addrOf k⟩) hrs hl h
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wE.S2.reg r = some v → v.eval (atE.envAt k (ghosts m0 openFrame (valsE a m0)) m0) = x → reg st'.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := ⟨m0, Host.addrOf k⟩) hl h).trans hx
    have push : ∀ x ≤ openFrame, slot m0 openFrame (openFrame - x) = rspOf m0 - BitVec.ofNat 64 x := fun x hx ↦ by
      have hx' := H.sub (n := x) (by omega)
      have hF := H.sub (n := openFrame) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [slot, toNat_add_ofNat _ _ (by omega), hF, hx']
      omega
    refine .done _ ⟨hl.2.2, ?_, hsame, fun w hw' ↦ ?_, rg .rsi (.var 19) (by decide +kernel) rfl, rg .rax (.bin .add .W64 (.var 33) (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.var 34) (.lit 63)))) (by decide +kernel) hend,
      rg .rcx (.bin .shl .W64 (.lit 1) (.var 19)) (by decide +kernel) hc'.2.1, rg .r12 (.var 33) (by decide +kernel) rfl, rg .r14 (.ptr 3 0) (by decide +kernel) (ptr0 _), rg .r15 (.ptr 1 0) (by decide +kernel) (ptr0 _),
      rg .rbx (.var 23) (by decide +kernel) rfl, rg .r8 (.lit 1) (by decide +kernel) rfl, rg .r9 (.var 23) (by decide +kernel) (BitVec.add_zero _).symm, rg .r11 (.bin .mul .W64 (.var 30) (.lit 56)) (by decide +kernel) ?_⟩
    · refine CallKept.start H ?_ ?_ (hl.1.df.trans hdf) (fun r hr' ↦ ?_) (hl.1.kept_ro hwf) hsame
      · have := hreg.2
        rw [List.append_assoc] at this
        exact (List.pairwise_append.mp this).2.1
      · exact rg .rsp (.ptr 0 8) (by decide +kernel) (body_rsp openFrame).symm
      · simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
        · have := word (o := 18008) (v := .var 24) (by decide +kernel)
          rwa [show (18008 : Nat) = openFrame - 48 from rfl, push _ (by decide)] at this
        · have := word (o := 18016) (v := .var 26) (by decide +kernel)
          rwa [show (18016 : Nat) = openFrame - 40 from rfl, push _ (by decide)] at this
        · have := word (o := 18024) (v := .var 27) (by decide +kernel)
          rwa [show (18024 : Nat) = openFrame - 32 from rfl, push _ (by decide)] at this
        · have := word (o := 18032) (v := .var 28) (by decide +kernel)
          rwa [show (18032 : Nat) = openFrame - 24 from rfl, push _ (by decide)] at this
        · have := word (o := 18040) (v := .var 29) (by decide +kernel)
          rwa [show (18040 : Nat) = openFrame - 16 from rfl, push _ (by decide)] at this
        · have := word (o := 18048) (v := .var 25) (by decide +kernel)
          rwa [show (18048 : Nat) = openFrame - 8 from rfl, push _ (by decide)] at this
    · simp only [startWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact word (o := 216) (v := .lit 1) (by decide +kernel)
      · exact word (o := 256) (v := .var 21) (by decide +kernel)
      · exact word (o := 280) (v := .var 18) (by decide +kernel)
      · exact word (o := 336) (v := .var 22) (by decide +kernel)
      · have := word (o := 18064) (v := .var 30) (by decide +kernel)
        rwa [show (Sym.var 30).eval _ = BitVec.ofNat 64 a.rest.length from rfl, nat64 (by omega)] at this
      · have := word (o := 18072) (v := .ptr 2 0) (by decide +kernel)
        rwa [show (Sym.ptr 2 0).eval _ = a.ring + BitVec.ofInt 64 0 from rfl, ptr0] at this
    · show BinOp.mul.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 56) = _
      rw [mul_lit, Nat.mul_comm, Nat.sub_zero]

/-- The values of the loop's ghosts, with `j` claims done. -/
def valsL (a : OpenArgs) (j : Nat) (len start : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a), BitVec.ofNat 64 (2 ^ a.μ), BitVec.ofNat 64 (ringBlock a.μ a.layout), a.ringBufs.claims, a.stackVec, a.claims,
    off a.claims (56 * j), BitVec.ofNat 64 (56 * (a.rest.length - j)), BitVec.ofNat 64 len, BitVec.ofNat 64 start]

/-- **A walk that writes nothing** leaves the memory as it is. -/
theorem quiet_leaf {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {lf : Leaf} (hwf : (A.envAt k g st.data).WFRo) (hl : lf.Holds (A.envAt k g st.data) k st') (hw : writesWithin lf.S [] = true)
    (q : BitVec 64) : st'.data.dmem.get? q = st.data.dmem.get? q := hl.1.sameOutside_within hwf hw q fun ⟨_, hp, _⟩ ↦ by cases hp

/-- **One claim**: its block is in the stack. -/
theorem head_step (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S)
    (hn : a.rest.length < 2 ^ 32) {j : Nat} (hj : j < a.rest.length) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 45)) (h : Head rt S σ T pool wp tb cell sc a m0 j st.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 45) ∧ Head rt S σ T pool wp tb cell sc a m0 (j + 1) st.data) st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨b1, b2, -, -, -, b6, -⟩ := ring_bounds hE
  have hE' := hE
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hcw, hcl, hcs⟩, hsl, -⟩ := hE'
  have hjm : j < (a.rest.map (pointOf a.μ)).length := by rw [List.length_map]; exact hj
  obtain ⟨⟨hv, -⟩, hoff, hval⟩ := hcs j hjm (by omega)
  rw [List.getElem_map] at hv hoff hval
  obtain ⟨f1, f2⟩ := claim_fits (hsl _ (List.getElem_mem hj))
  generalize pointOf a.μ a.rest[j] = c at hv hoff hval f1 f2
  -- The claim's region.
  have hr0 : Seen S m0 16 m0.dmem (off a.claims (56 * j), 56) := by
    have hreg := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hin : (a.claims, stackClaimBytes * a.rest.length) ∈ a.regions := by simp [OpenArgs.regions]
    have hz := (hreg.1 _ (List.mem_append_left _ (List.mem_append_left _ hin))).1
    have hmc : Mapped m0.dmem (off a.claims (56 * j)) 56 := mapped_words (n := 7) fun i hi ↦ by
      by_cases h3 : i < 3
      · exact vec_mapped hv h3
      · by_cases h4 : i = 3
        · subst h4
          exact usize_mapped hoff
        · have hb := ProverAsm.Transcript.X64Tier.BytesAt.mapped hval
          rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length] at hb
          intro t ht
          have := hb (8 * (i - 4) + t) (by omega)
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
          rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + t = 32 + (8 * (i - 4) + t) by omega]
    have hw1 : NoWrap a.claims (stackClaimBytes * a.rest.length) := hz.1
    have hw := hw1
    unfold NoWrap stackClaimBytes at hw
    have e : (off a.claims (56 * j)).toNat = a.claims.toNat + 56 * j := toNat_add_ofNat _ _ (by omega)
    have hw' : NoWrap (off a.claims (56 * j)) 56 := by unfold NoWrap; omega
    have hsub : ∀ q, InRange (off a.claims (56 * j)) 56 q → InRange a.claims (stackClaimBytes * a.rest.length) q := fun q hq ↦ by
      have := (inRange_iff hw').mp hq
      exact (inRange_iff hw1).mpr (by unfold stackClaimBytes; omega)
    exact ⟨Nat.zero_lt_succ _, hw', hmc, fun q hq ↦ Fragment.not_scratchRet_of_offStack hrt.1 hz (hsub q hq), fun i hi hq ↦
      (hI.arg.2 _ (inRange_lt' hi)).2.2.1 ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hin)), hsub _ hq⟩⟩
  have same : ∀ q, ¬ scratchRet m0 S q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ h.same q fun hx ↦ hq (H.stkR.mpr (by have := H.stk.mp hx; omega))
  have hr : ∀ r ∈ [(off a.claims (56 * j), 56)], Seen S m0 16 st.data.dmem r := fun r hr' ↦ by
    rw [List.mem_singleton.mp hr']
    exact hr0.keep fun q hq ↦ same q (hr0.stack q hq)
  have hwd : ∀ {o v : Nat}, UsizeAt m0.dmem (off (off a.claims (56 * j)) o) v → o + 8 ≤ 56 → WordAt st.data.dmem (off a.claims (56 * j) + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v).toNat := fun hu ho ↦ by
    rw [nat64 hu.1]
    refine (wordAt_of_usizeAt hu).of_agree fun i hi ↦ same _ (hr0.stack _ ?_)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hpw : [(off a.claims (56 * j), 56)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have hfm := frameReg_map H hAr h.kept hS
  have hrs : atL.regions (ghosts m0 openFrame (valsL a j c.lowPoint.length c.offset)) = frameReg m0 openFrame 16 :: [(off a.claims (56 * j), 56)] := rfl
  have hwf := tmpl_wf (k := k) (st := st) H hAr hS hfm hrs hr hpw
  have hc := (count_lit ⟨c.lowPoint.length, by omega⟩).2.2
  have hc' := (count_lit ⟨c.lowPoint.length, by omega⟩).2.1
  simp only at hc hc'
  have hfit : 2 ^ c.lowPoint.length ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  refine tmpl_walk (s0 := st) H hAr hS hfm hp wL ⟨rfl, rfl, rfl⟩ hrs hr hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ by cases hp') ⟨trivial, trivial, trivial, trivial⟩ (.refl _)
    ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · simp only [atL, loopR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine h.kept.rsp.trans ?_
      exact body_rsp openFrame
    · exact h.rsi
    · exact h.rax
    · exact h.rcx
    · exact h.r12
    · exact h.r14
    · exact h.rbx
    · exact h.r8
    · exact h.r15
    · exact h.r9.trans (ptr0 _).symm
    · exact h.r11
  · simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hw'
    obtain ⟨_, -, -, hlen, -⟩ := hv
    rcases hw' with rfl | rfl
    · exact ⟨rfl, hwd hlen (by decide)⟩
    · exact ⟨rfl, hwd hoff (by decide)⟩
  · -- There is a claim left.
    exfalso
    have hz : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (56 * (a.rest.length - j))) (BitVec.ofNat 64 (56 * (a.rest.length - j)))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [show BinOp.and.apply .W64 (BitVec.ofNat 64 (56 * (a.rest.length - j))) (BitVec.ofNat 64 (56 * (a.rest.length - j))) = BitVec.ofNat 64 (56 * (a.rest.length - j)) by
      show ext .W64 (low .W64 _ &&& low .W64 _) = _
      rw [ext64, low64, BitVec.and_self], eq_lit (by omega) (by decide), decide_eq_true_iff] at hz
    omega
  · have hq := quiet_leaf hwf hl (by decide +kernel)
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wL.S1.reg r = some v → v.eval (atL.envAt k (ghosts m0 openFrame (valsL a j c.lowPoint.length c.offset)) st.data) = x → reg st'.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    obtain ⟨hk, -, -⟩ := tmpl_leaf (f' := openFrame) H hAr h.kept (by decide) hS hrs hr hpw hl (o := 8) (by decide +kernel) (by omega) (lim := []) (by decide +kernel) (fun _ hp' ↦ by cases hp')
    refine .done _ ⟨hl.2.2, hk, fun q hq' ↦ (hq q).trans (h.same q hq'), fun w hw' ↦ (h.words w hw').of_agree fun i _ ↦ hq _, rg .rsi (.var 18) (by decide +kernel) rfl, rg .rax (.var 19) (by decide +kernel) rfl,
      rg .rcx (.var 20) (by decide +kernel) rfl, rg .r12 (.var 21) (by decide +kernel) rfl, rg .r14 (.var 22) (by decide +kernel) rfl, rg .r15 (.var 23) (by decide +kernel) rfl, rg .rbx (.var 24) (by decide +kernel) rfl,
      rg .r8 (.lit 1) (by decide +kernel) rfl, rg .r9 (.ptr 1 56) (by decide +kernel) ?_, rg .r11 (.bin .add .W64 (.lit 18446744073709551560) (.var 26)) (by decide +kernel) ?_⟩
    · show off a.claims (56 * j) + BitVec.ofNat 64 56 = _
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 56 * j + 56 = 56 * (j + 1) by omega]
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551560) (BitVec.ofNat 64 (56 * (a.rest.length - j))) = _
      rw [add_lit]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · -- The claim's block ends in the stack.
    exfalso
    have h' : (CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 c.offset) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
        (BitVec.ofNat 64 c.lowPoint.length))))) (BitVec.ofNat 64 (2 ^ a.μ)) ||
      CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 c.offset) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
        (BitVec.ofNat 64 c.lowPoint.length))))) (BitVec.ofNat 64 (2 ^ a.μ))) = false := hl.2.1.1
    rw [hc, hc', add_lit, ult_lit (by omega) (by omega), eq_lit (by omega) (by omega)] at h'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
    omega

/-- **All claims.** -/
theorem head_all (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S)
    (hn : a.rest.length < 2 ^ 32) : ∀ i j : Nat, j + i = a.rest.length → ∀ st : MachineState, st.pc = Host.addrOf (k + 45) → Head rt S σ T pool wp tb cell sc a m0 j st.data →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 45) ∧ Head rt S σ T pool wp tb cell sc a m0 a.rest.length st.data) st
  | 0, j, hj, st, hpc, h => .done _ ⟨hpc, by rwa [show a.rest.length = j by omega]⟩
  | i + 1, j, hj, st, hpc, h => (head_step hp hE hI htb hS hn (by omega) hpc h).bind fun st' ⟨hpc', h'⟩ ↦ head_all hp hE hI htb hS hn i (j + 1) (by omega) st' hpc' h'

/-- The values of the ghosts after the loop. -/
def valsX (a : OpenArgs) : List (BitVec 64) :=
  [BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a), BitVec.ofNat 64 (2 ^ a.μ), BitVec.ofNat 64 (ringBlock a.μ a.layout), a.ringBufs.claims, a.stackVec, a.claims,
    a.stackBuf, BitVec.ofNat 64 a.stack.length, BitVec.ofNat 64 a.rest.length, a.data, a.ps, a.config, a.ring]

omit [Host] in
/-- The code's minimum of the stack's length and `y`. -/
theorem min_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (min y x) := by
  rw [ult_lit hx hy]
  by_cases h : x < y
  · rw [decide_eq_true h, Nat.min_eq_right h.le]
    rfl
  · rw [decide_eq_false h, Nat.min_eq_left (by omega)]
    rfl

/-- The words of the frame at directive 86. -/
theorem ring_words (hE : OpenPre rt S σ T pool wp tb cell sc a m0) {st st' : MachineState} (hrs : atX.regions (ghosts m0 openFrame (valsX a)) = frameReg m0 openFrame 16 :: [(a.stackVec, 24)])
    (hl : (⟨[(.cmp .ult .W64 (.var 19) (.ite (.cmp .ult .W64 (.var 26) (.var 21)) (.var 26) (.var 21)), false), (.not (.cmp .ult .W64 (.bin .add .W64 (.var 27) (.lit 1)) (.lit 513)), false)], wX.S2, .at 86⟩ : Leaf).Holds
      (atX.envAt k (ghosts m0 openFrame (valsX a)) st.data) k st') (hn' : a.rest.length + 1 ≤ 512) : ∀ w ∈ openKept a, OfrWord m0 w.1 w.2 st'.data := by
  obtain ⟨b1, b2, -, b4, b5, b6, -⟩ := ring_bounds hE
  have word : ∀ {o n : Nat} (v : Sym) {x : BitVec 64}, hasWord atX wX.S2 0 (o + 8) v = true → v.eval (atX.envAt k (ghosts m0 openFrame (valsX a)) st.data) = x → x.toNat = n →
      OfrWord m0 o n st'.data := fun v x h hx hn ↦ by
    have := tmpl_word (st := st) hrs hl h
    rw [hx, hn] at this
    exact this
  intro w hw'
  simp only [openKept, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact word (o := 16) (.ptr 1 0) (x := a.stackVec) (by decide +kernel) (ptr0 _) rfl
  · exact word (o := 72) (.var 18) (x := BitVec.ofNat 64 a.μ) (by decide +kernel) rfl (nat64 (by omega))
  · exact word (o := 88) (.bin .add .W64 (.var 27) (.lit 1)) (x := BitVec.ofNat 64 (a.rest.length + 1)) (by decide +kernel) (add_lit _ _) (nat64 (by omega))
  · exact word (o := 128) (.var 24) (x := a.claims) (by decide +kernel) rfl rfl
  · exact word (o := 216) (.lit 1) (x := BitVec.ofNat 64 1) (by decide +kernel) rfl rfl
  · exact word (o := 256) (.var 28) (x := a.data) (by decide +kernel) rfl rfl
  · exact word (o := 272) (.var 21) (x := BitVec.ofNat 64 (ringBlock a.μ a.layout)) (by decide +kernel) rfl (nat64 (by omega))
  · exact word (o := 280) (.var 29) (x := a.ps) (by decide +kernel) rfl rfl
  · exact word (o := 336) (.var 30) (x := a.config) (by decide +kernel) rfl rfl
  · exact word (o := 440) (.lit 2) (x := BitVec.ofNat 64 2) (by decide +kernel) rfl rfl
  · exact word (o := 472) (.lit 0) (x := BitVec.ofNat 64 0) (by decide +kernel) rfl rfl
  · exact word (o := 18064) (.var 27) (x := BitVec.ofNat 64 a.rest.length) (by decide +kernel) rfl (nat64 (by omega))
  · exact word (o := 18072) (.var 31) (x := a.ring) (by decide +kernel) rfl rfl

/-- **Directive 86**, from the loop's end. -/
theorem ring_leaf (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S) (hn' : a.rest.length + 1 ≤ 512)
    {st st' : MachineState} (h : Head rt S σ T pool wp tb cell sc a m0 a.rest.length st.data) (hr : ∀ r ∈ [(a.stackVec, 24)], Seen S m0 16 st.data.dmem r)
    (hpw : [(a.stackVec, 24)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hlen : a.stack.length < 2 ^ 64)
    (hl : (⟨[(.cmp .ult .W64 (.var 19) (.ite (.cmp .ult .W64 (.var 26) (.var 21)) (.var 26) (.var 21)), false), (.not (.cmp .ult .W64 (.bin .add .W64 (.var 27) (.lit 1)) (.lit 513)), false)], wX.S2, .at 86⟩ : Leaf).Holds
      (atX.envAt k (ghosts m0 openFrame (valsX a)) st.data) k st') :
    AtRing rt S σ T pool wp tb cell sc a m0 σ taken st'.data := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hbuf := buf_end hE
  have hfm := frameReg_map H hAr h.kept hS
  have hrs : atX.regions (ghosts m0 openFrame (valsX a)) = frameReg m0 openFrame 16 :: [(a.stackVec, 24)] := rfl
  have hwf := tmpl_wf (k := k) (st := st) H hAr hS hfm hrs hr hpw
  obtain ⟨b1, b2, -, b4, b5, b6, -⟩ := ring_bounds hE
  have hlo := min_lit (x := a.stack.length) (y := ringBlock a.μ a.layout) hlen (by omega)
  have hhi := min_lit (x := a.stack.length) (y := ringBlock a.μ a.layout + ringSize a) hlen (by omega)
  have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wX.S2.reg r = some v → v.eval (atX.envAt k (ghosts m0 openFrame (valsX a)) st.data) = x → reg st'.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
  have word : ∀ {o n : Nat} (v : Sym) {x : BitVec 64}, hasWord atX wX.S2 0 (o + 8) v = true → v.eval (atX.envAt k (ghosts m0 openFrame (valsX a)) st.data) = x → x.toNat = n →
      OfrWord m0 o n st'.data := fun v x h hx hn ↦ by
    have := tmpl_word (st := st) hrs hl h
    rw [hx, hn] at this
    exact this
  obtain ⟨hk, hfr, hoth⟩ := tmpl_leaf (f' := openFrame) H hAr h.kept (by decide) hS hrs hr hpw hl (o := 8) (by decide +kernel) (by omega) (lim := [(0, 24, 488)]) (by decide +kernel) fun p hp' ↦ by
    rw [List.mem_singleton.mp hp']
    exact .inl ⟨rfl, by decide⟩
  have hsame : SameOutside m0.dmem st'.data.dmem (scratch m0 S) := fun q hq ↦ ((hl.1.sameOutside_within hwf (show writesWithin wX.S2 [(0, 24, 488)] = true by decide +kernel)) q
    fun ⟨p, hp', b, n, hb, h3, h4⟩ ↦ hq (by
      rw [List.mem_singleton] at hp'
      subst hp'
      have hb : some (frameReg m0 openFrame 16) = some (b, n) := hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h1 := H.rsp
      have h5 := H.sub (n := openFrame + 8) hS
      simp only [openFrame] at h3 h4 h5 hS
      exact H.stk.mpr (by omega))).trans (h.same q hq)
  have same' : ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ hsame q fun hx ↦ hq (H.stkR.mpr (by have := H.stk.mp hx; omega))
  have hpsoff : ∀ i < proverStateBytes, ¬ scratchRet m0 S (a.ps + BitVec.ofNat 64 i) := fun i hi hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, inRange_lt' hi⟩
  have hps := hE.2.2.2.2.2.2.2.1
  refine ⟨⟨hk, fun q hq ↦ hsame q fun hx ↦ hq (.inr (.inl hx)), fun w hw' ↦ ?_, fun b hb ↦ List.mem_append_left _ hb⟩, ?_, rg .rbx (.lit 1) (by decide +kernel) rfl, ?_, ?_, ?_, word (o := 104) (.var 22) (x := a.ringBufs.claims) (by decide +kernel) rfl rfl⟩
  · exact ring_words hE hrs hl hn' w hw'
  · obtain ⟨⟨bs, hbs, hbs'⟩, hrest⟩ := hps
    refine ⟨a.sponge, a.psBufs, ⟨rfl, rfl, hbs.1, rfl⟩, Eqs.proverState (own := taken) (fun i hi ↦ same' _ (hpsoff i hi)) (fun b hb q hq ↦ same' q fun hx ↦
      H.stk_blocks hx ⟨b, List.mem_cons_of_mem _ hb, hq⟩) (fun x hx ↦ List.mem_append_right _ hx) ⟨⟨bs, hbs, hbs'⟩, hrest⟩, fun b hb ↦ List.mem_append_right _ hb⟩
  · have := rg .r14 (.ite (.cmp .ult .W64 (.var 26) (.var 21)) (.var 26) (.var 21)) (by decide +kernel) rfl
    rw [this]
    show (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 (ringBlock a.μ a.layout)) then BitVec.ofNat 64 a.stack.length else BitVec.ofNat 64 (ringBlock a.μ a.layout)).toNat = _
    rw [hlo, nat64 (by omega)]
  · have := rg .r13 (.ite (.cmp .ult .W64 (.var 26) (.var 19)) (.var 26) (.var 19)) (by decide +kernel) rfl
    rw [this]
    show (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a)) then BitVec.ofNat 64 a.stack.length else
      BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a)).toNat = _
    rw [hhi, nat64 (by omega)]
    rfl
  · have e : BinOp.add.apply .W64 a.stackBuf (BinOp.mul.apply .W64 (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 (ringBlock a.μ a.layout)) then
        BitVec.ofNat 64 a.stack.length else BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BitVec.ofNat 64 8)) = BitVec.ofNat 64 (a.stackBuf.toNat + 8 * min (ringBlock a.μ a.layout) a.stack.length) := by
      rw [hlo, mul_lit]
      conv => lhs; rw [show a.stackBuf = BitVec.ofNat 64 a.stackBuf.toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
      rw [add_lit, Nat.mul_comm]
    refine word (o := 80) (.bin .add .W64 (.var 25) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.var 26) (.var 21)) (.var 26) (.var 21)) (.lit 8))) (by decide +kernel) e (nat64 ?_)
    have hm : min (ringBlock a.μ a.layout) a.stack.length ≤ a.stack.length := Nat.min_le_right _ _
    omega

/-- **From the loop's end to directive 86.** -/
theorem to_ring (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S)
    (hn : a.rest.length + 1 ≤ maxStackedClaims) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 45)) (h : Head rt S σ T pool wp tb cell sc a m0 a.rest.length st.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 86) ∧ AtRing rt S σ T pool wp tb cell sc a m0 σ taken st.data) st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨b1, b2, -, b4, b5, b6, -⟩ := ring_bounds hE
  have hr0 := (entry_regs hE hI).1 _ List.mem_cons_self
  have hsv := hE.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hn' : a.rest.length + 1 ≤ 512 := hn
  have same : ∀ q, ¬ scratchRet m0 S q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ h.same q fun hx ↦ hq (H.stkR.mpr (by have := H.stk.mp hx; omega))
  have hr : ∀ r ∈ [(a.stackVec, 24)], Seen S m0 16 st.data.dmem r := fun r hr' ↦ by
    rw [List.mem_singleton.mp hr']
    exact hr0.keep fun q hq ↦ same q (hr0.stack q hq)
  have hwd : ∀ {o v : Nat}, UsizeAt m0.dmem (off a.stackVec o) v → o + 8 ≤ 24 → WordAt st.data.dmem (a.stackVec + BitVec.ofNat 64 o) 8 v := fun hu ho ↦
    (wordAt_of_usizeAt hu).of_agree fun i hi ↦ same _ (hr0.stack _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)))
  obtain ⟨cap, -, hv8, hv16, -⟩ := hsv
  have hlen : a.stack.length < 2 ^ 64 := hv16.1
  have hpw : [(a.stackVec, 24)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have hfm := frameReg_map H hAr h.kept hS
  have hrs : atX.regions (ghosts m0 openFrame (valsX a)) = frameReg m0 openFrame 16 :: [(a.stackVec, 24)] := rfl
  have hlo := min_lit (x := a.stack.length) (y := ringBlock a.μ a.layout) hlen (by omega)
  refine tmpl_walk (s0 := st) H hAr hS hfm hp wX ⟨rfl, rfl, rfl⟩ hrs hr hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ by cases hp') ⟨trivial, trivial, trivial, trivial⟩ (.refl _)
    ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · simp only [atX, loopR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine h.kept.rsp.trans ?_
      exact body_rsp openFrame
    · exact h.rsi
    · exact h.rax
    · exact h.rcx
    · exact h.r12
    · exact h.r14
    · exact h.rbx
    · exact h.r8
    · exact h.r15.trans (ptr0 _).symm
    · refine h.r11.trans ?_
      rw [Nat.sub_self]
      rfl
  · simp only [atX, List.mem_cons, List.not_mem_nil, or_false] at hw'
    have w1 := h.words (216, 1) (by simp [startWords])
    have w2 := h.words (256, a.data.toNat) (by simp [startWords])
    have w3 := h.words (280, a.ps.toNat) (by simp [startWords])
    have w4 := h.words (336, a.config.toNat) (by simp [startWords])
    have w5 := h.words (18064, a.rest.length) (by simp [startWords])
    have w6 := h.words (18072, a.ring.toNat) (by simp [startWords])
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, hwd hv8 (by decide)⟩
    · refine ⟨rfl, ?_⟩
      show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 a.stack.length).toNat
      rw [nat64 hlen]
      exact hwd hv16 (by decide)
    · exact ⟨rfl, word_in (n := 16) (x := BitVec.ofNat 64 1) w1 rfl⟩
    · exact ⟨rfl, word_in (n := 16) w2 rfl⟩
    · exact ⟨rfl, word_in (n := 16) w3 rfl⟩
    · exact ⟨rfl, word_in (n := 16) w4 rfl⟩
    · exact ⟨rfl, word_in (n := 16) w5 (nat64 (by omega))⟩
    · exact ⟨rfl, word_in (n := 16) w6 rfl⟩
  · -- The claims are at most 512.
    exfalso
    have hz : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 513)) = true := hl.2.1.1
    rw [add_lit, ult_lit (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at hz
    omega
  · -- The slice's start is not after its end.
    exfalso
    have hz : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout + ringSize a)) (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 (ringBlock a.μ a.layout)) then
      BitVec.ofNat 64 a.stack.length else BitVec.ofNat 64 (ringBlock a.μ a.layout)) = true := hl.2.1.1
    rw [hlo, ult_lit (by omega) (by omega), decide_eq_true_iff] at hz
    omega
  · exact .done _ ⟨hl.2.2, ring_leaf hE hI htb hS hn' h hr hpw hlen hl⟩

/-- **The checks**: from the entry to directive 86. -/
public theorem checks (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : openFrame + 8 ≤ S)
    (hn : a.rest.length + 1 ≤ maxStackedClaims) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 86) ∧ AtRing rt S σ T pool wp tb cell sc a m0 σ (a.owned ++ a.psBufs.blocks) st.data) ⟨m0, Host.addrOf k⟩ := by
  have hn' : a.rest.length + 1 ≤ 512 := hn
  exact (to_head hp hE hI htb hS (by omega)).bind fun st ⟨hpc, h⟩ ↦ (head_all hp hE hI htb hS (by omega) a.rest.length 0 (by omega) st hpc h).bind fun st ⟨hpc, h⟩ ↦
    to_ring hp hE hI htb hS hn hpc h

end

end ProverAsm.Whir.Open.Checks

#guard_axioms ProverAsm.Whir.Open.Checks.checks
