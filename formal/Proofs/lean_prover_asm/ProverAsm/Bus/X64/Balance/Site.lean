module

public import ProverAsm.Bus.X64.Balance.AtPoint
public import ProverAsm.Contract.Bus.AddScalarSite
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The transcript's calls in `leaf::prove_balance`

- `Body.site`: at any cut, what an inlined `observe` and `send` of a scalar asks of the state (`SiteAt`).
- `Body.sentBack`: a cut's `Body` and transcript after a `send`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.AddScalarSite (Site SiteAt)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Protocol.Compile (Sponge)

public section

variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {δ : Nat} {m m' : MachineData} {q : BitVec 64} {pv : VecHdr} {sp : Sponge} {bytes bs : List UInt8}

omit [Kraken.Labels] in
theorem exists_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [Kraken.Labels] in
theorem sub_nat (x : BitVec 64) (n : Nat) (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hn]
  omega

/-- The regions that the call has and only reads: the `tls_index`es, the tables, the round constants, the jump tables. -/
@[expose] def readOnly : List (BitVec 64 × Nat) := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
  [(TranscriptTier.rcAddr, TranscriptTier.rcSize), jumpTableRegion pushTermsJT pushTermsArms, jumpTableRegion accumulateFormJT accumulateFormArms]

/-- **A region of data that is only read**: no code of the call writes it, and it is off the stack arguments. -/
theorem AtEntry.roAt (h : AtEntry c) {r : BitVec 64 × Nat} (hm : r ∈ readOnly) (hmap : Mapped c.m0.dmem r.1 r.2) :
    RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 [r] ∧ ∀ i < 64, ¬ InRange r.1 r.2 (off (off (rspOf c.m0) 8) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, hsc, -, ⟨-, -, -, hsh, -, -⟩, -, -, -, -, -, -⟩ := h.call.pre
  have htb := h.call.tbs
  rw [htb] at hro hsc hsh
  obtain ⟨⟨hrw, -⟩, hro', hap⟩ := hro
  have hr := hro' _ hm
  have no : ∀ r' ∈ (off (rspOf c.m0) 8, 64) :: ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) ++ [(c.tb + addrOf inTaskDtpoffLabel, 1)], ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q := fun r' hx q hq hq' ↦
    not_both_of_apart (hap _ hm r' hx) hr.1.1 (hrw r' hx).1.1 hq hq'
  refine ⟨⟨fun r' hx ↦ ?_, fun r' hx ↦ ?_, fun q ⟨r', hx, hq⟩ ↦ ?_⟩, fun i hi hq ↦ no _ List.mem_cons_self _ hq (inRange_lt' hi)⟩
  · rw [List.mem_singleton.mp hx]
    exact hmap
  · rw [List.mem_singleton.mp hx]
    exact ⟨hr.1, hr.2.2⟩
  · rw [List.mem_singleton.mp hx] at hq
    obtain ⟨i, hi, e⟩ := exists_off hq
    refine ⟨e ▸ hr.2.1 i hi, fun hx ↦ (inRegions_app.mp hx).elim (fun hx ↦ hsc q hx ⟨_, List.mem_append_right _ hm, hq⟩) fun ⟨r', hr', hq'⟩ ↦
      no r' (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))) q hq hq', fun hx ↦ (hsh q hx).2.2.2 (inRegions_app.mpr (.inr ⟨_, List.mem_append_right _ hm, hq⟩)), fun he ↦ ?_⟩
    exact no _ (List.mem_append_right _ (List.mem_singleton_self _)) q hq (by rw [he]; exact inRange_self Nat.zero_lt_one)

/-- **The round constants** are only read. -/
theorem AtEntry.rc (h : AtEntry c) : RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ∧ ∀ i < 64, ¬ InRange TranscriptTier.rcAddr TranscriptTier.rcSize (off (off (rspOf c.m0) 8) i) := by
  refine h.roAt (List.mem_append_right _ List.mem_cons_self) ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hps, -⟩ := h.call.pre
  exact ProverAsm.Transcript.X64Tier.BytesAt.mapped hps.2.2

/-- The stack arguments are off the GOT slots. -/
theorem AtEntry.argGot (h : AtEntry c) : ∀ i < 64, GotApart (off (off (rspOf c.m0) 8) i) 1 := fun i hi l hl j hj hq ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨hrw, -⟩, -, -⟩, -, -, -, -, -, -, -, -, -, -⟩ := h.call.pre
  obtain ⟨k, hk, e⟩ := exists_off hq
  obtain rfl : k = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact (hrw _ List.mem_cons_self).2.2 l hl j hj (e ▸ inRange_lt' hi)

/-- **The stack arguments are as at the entry.** -/
theorem Body.arg (hE : AtEntry c) (h : Body c σ' lines own δ m) {i : Nat} (hi : i < 64) : m.dmem.get? (off (off (rspOf c.m0) 8) i) = c.m0.dmem.get? (off (off (rspOf c.m0) 8) i) := by
  have hA := hE.args
  have H := hE.home
  obtain ⟨h1, h2, h3⟩ := hA.still i hi
  have hw := hA.wrap
  have hr := H.rsp
  refine h.call.quiet (hA.map i hi) (fun hx ↦ h1 (.inl hx)) (fun hx ↦ ?_) (fun hx ↦ (scr_now (sc := c.sc) (lines' := c.sc.lines) hx).elim (fun hc ↦ h2 (.inr (.inr hc))) h1) (fun hx ↦ h2 (.inl (.inl hx)))
    (fun hT hx ↦ h2 (.inr (.inl (hx.elim (fun hx ↦ .inr ⟨hT, hx⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩)))) (hA.task i hi) h3
  have e : (off (off (rspOf c.m0) 8) i).toNat = (rspOf c.m0).toNat + 8 + i := by
    have h8 : (off (rspOf c.m0) 8).toNat = (rspOf c.m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    rw [off, toNat_add_ofNat _ _ (by omega), h8]
  have := H.stkR.mp hx
  omega

/-- A word of the stack arguments, as a word of the frame. -/
theorem Body.argPs (hE : AtEntry c) (h : Body c σ' lines own δ m) : FW c m 2520 (balancePs c.m0).toNat := by
  have hw := hE.args.map
  have e : ∀ i, bf c.m0 2520 + BitVec.ofNat 64 i = off (off (rspOf c.m0) 8) (56 + i) := fun i ↦ by
    unfold bf off
    rw [BitVec.ofNat_add 56 i]
    generalize BitVec.ofNat 64 i = x
    generalize rspOf c.m0 = y
    bv_omega
  have h0 : WordAt c.m0.dmem (bf c.m0 2520) 8 (balancePs c.m0).toNat := by
    refine ⟨fun i hi ↦ by rw [e]; exact hw _ (by omega), ?_⟩
    have hb : bf c.m0 2520 = off (rspOf c.m0) (8 * 8) := by unfold bf off; generalize rspOf c.m0 = y; bv_omega
    have hlt : wordOf c.m0.dmem (off (rspOf c.m0) (8 * 8)) 8 < 2 ^ 64 := wordOf_lt_pow _ _ 8
    rw [hb, balancePs, stackArg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Eqs.wordAt (n := 8) (fun i hi ↦ by rw [e]; exact h.arg hE (by omega)) h0

/-- **What the inlined `observe` and `send` ask of the state**, at any cut of the body. -/
theorem Body.site (hE : AtEntry c) (h : Body c σ' lines (psBlocks c pv ++ R) 0 m) (hs : Sent c pv sp bytes σ' m) (hS : 2464 ≤ c.S) (s : Site) (hf : s.frame = 2528) (hp : s.psSlot = 2520) :
    SiteAt s c.rt (c.S - 2456) σ' sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv } (balancePs c.m0) m := by
  have H := hE.home
  have hA := hE.args
  have hk := h.call
  have h1 := H.rsp
  have hw := hA.wrap
  have hrsp : rspOf m = rspOf c.m0 - 2456#64 := hk.rsp
  have h2 : (rspOf c.m0 - 2456#64).toNat = (rspOf c.m0).toNat - 2456 := H.sub (n := 2456) (by omega)
  have sl : ∀ i, rspOf m + BitVec.ofNat 64 i = slot c.m0 2456 i := fun i ↦ by rw [hrsp]; rfl
  obtain ⟨hrc, hrca⟩ := hE.rc
  -- A byte of the stack, the frame or the arguments.
  have hin : ∀ {q}, InRange (rspOf m - BitVec.ofNat 64 (c.S - 2456)) (c.S - 2456 + 2528) q → scratchRet c.m0 c.S q ∨ ∃ i < 64, q = off (off (rspOf c.m0) 8) i := fun {q} hq ↦ by
    have e : rspOf m - BitVec.ofNat 64 (c.S - 2456) = rspOf c.m0 - BitVec.ofNat 64 c.S := by
      rw [hrsp]
      have := H.sub (n := c.S) le_rfl
      apply BitVec.eq_of_toNat_eq
      rw [this, sub_nat _ _ (by rw [h2]; omega), h2]
      omega
    rw [e] at hq
    have h3 := H.sub (n := c.S) le_rfl
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    have h4 : (rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - c.S + i := by rw [toNat_add_ofNat _ _ (by omega), h3]
    by_cases hc : i < c.S + 8
    · exact .inl (H.stkR.mpr (by omega))
    · refine .inr ⟨i - c.S - 8, by omega, BitVec.eq_of_toNat_eq ?_⟩
      have h8 : (off (rspOf c.m0) 8).toNat = (rspOf c.m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      rw [h4, off, toNat_add_ofNat _ _ (by omega), h8]
      omega
  have hpsR : ∀ q, InRange (balancePs c.m0) 288 q → InRegions ((balancePs c.m0, ProverAsm.Statement.Whir.proverStateBytes) :: c.a.ps.heap.blocks) q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have hroOwn : ∀ b ∈ psBlocks c pv ++ R, ∀ q, InRange b.1 b.2 q → ¬ InRange TranscriptTier.rcAddr TranscriptTier.rcSize q := fun b hb q hq hq' ↦ by
    obtain ⟨g1, g2, -, -⟩ := hrc.free q ⟨_, List.mem_singleton_self _, hq'⟩
    refine (hk.own_src hb hq).elim (fun hx ↦ ?_) fun ⟨r, hr, hx⟩ ↦ g2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hx⟩
    rcases hx with hx | hx | ⟨i, hi, hl⟩
    · exact g1 hx
    · exact not_none_of_some (mapped_in (hrc.map _ (List.mem_singleton_self _)) hq') hx
    · obtain ⟨r, hr, hx⟩ := line_region hi hl
      exact g2 ⟨r, List.mem_append_left _ hr, hx⟩
  have hsub : ∀ b ∈ psBlocks c pv, b ∈ psBlocks c pv ++ R := fun b hb ↦ List.mem_append_left _ hb
  have hpw := (H.regs _ List.mem_cons_self).1.1
  have hcw := (hrc.off _ (List.mem_singleton_self _)).1.1
  have hfw : NoWrap (rspOf m - BitVec.ofNat 64 (c.S - 2456)) (c.S - 2456 + 2528) := by
    have key : ∀ a S k j M : Nat, S ≤ a → a + 8 + 64 ≤ M → k ≤ S → j = k + 72 → a - k - (S - k) + (S - k + j) ≤ M := by
      intro a S k j M _ _ _ _
      omega
    have h3 : (rspOf m - BitVec.ofNat 64 (c.S - 2456)).toNat = (rspOf c.m0).toNat - 2456 - (c.S - 2456) := by rw [hrsp, sub_nat _ _ (by rw [h2]; omega), h2]
    unfold NoWrap
    rw [h3]
    exact key _ _ _ _ _ h1.1 hw (Nat.le_trans (by decide) hS) rfl
  have hp0 : 0 < TranscriptTier.psSize := by decide
  have hc0 : 0 < TranscriptTier.rcSize := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk.df
  · exact by have := H.align; rw [hrsp, h2]; omega
  · exact hk.rtPre H (by omega) (by omega)
  · exact fun i hi ↦ by
      rw [hf] at hi
      have := frameReg_map H hA hk (F := 2456) hS (i + 8) (by show i + 8 < 2456 + 16 + 64; omega)
      rwa [frame_slot, ← sl] at this
  · exact fun q ⟨r, hr, hq⟩ ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hf] at hq
        obtain ⟨i, hi, rfl⟩ := exists_off hq
        rw [sl]
        exact fun hx ↦ hk.still_rt (slot_cases H hA (F := 2456) (by omega) (by omega)).1 (.inl hx)
      · obtain rfl := List.mem_singleton.mp hr
        exact fun hx ↦ (hk.mine H (by omega) (.inr (.inl hq))).2.1 (.inl hx)
  · exact fun l hl i hi hq ↦ by
      rw [hf] at hq
      have hq' : InRange (rspOf m - BitVec.ofNat 64 (c.S - 2456)) (c.S - 2456 + 2528) (gotAddr l + BitVec.ofNat 64 i) := by
        obtain ⟨j, hj, e⟩ := exists_off hq
        have h5 : (rspOf m - BitVec.ofNat 64 (c.S - 2456)).toNat = (rspOf m).toNat - (c.S - 2456) := sub_nat _ _ (by rw [hrsp, h2]; omega)
        rw [e, show rspOf m + BitVec.ofNat 64 j = rspOf m - BitVec.ofNat 64 (c.S - 2456) + BitVec.ofNat 64 (c.S - 2456 + j) by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]]
        exact inRange_lt' (by omega)
      rcases hin hq' with hx | ⟨j, hj, e⟩
      · exact H.rt.2.2.2.2.2 l hl i hi hx
      · exact hE.argGot j hj l hl i hi (by rw [e]; exact inRange_self Nat.zero_lt_one)
  · exact (H.regs _ List.mem_cons_self).2.2
  · exact fun i hi ↦ (hrc.now H hk ⟨_, List.mem_singleton_self _, inRange_lt' hi⟩).1.trans (hE.call.pre.2.2.2.2.2.2.2.2.2.2.2.1.2.2 i hi)
  · have e : frameAt m 2520 = bf c.m0 2520 := sl 2520
    rw [hp, e]
    exact h.argPs hE
  · exact hs.2
  · exact hs.1
  · rw [hf]
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, (List.pairwise_append.mp hk.own.apart).1⟩⟩⟩⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact hfw
      · exact hcw
      · exact hpw
      · exact (own_live hk (hsub r hr)).2.1
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact Fragment.apart_of_disjoint (by omega) hc0 hfw hcw fun q hq hq' ↦ (hin hq).elim (hrc.now H hk ⟨_, List.mem_singleton_self _, hq'⟩).2.2.2.2.2 fun ⟨i, hi, e⟩ ↦ hrca i hi (e ▸ hq')
      · exact Fragment.apart_of_disjoint (by omega) hp0 hfw hpw fun q hq hq' ↦ (hin hq).elim (fun hx ↦ H.stk_blocks hx (hpsR q hq')) fun ⟨i, hi, e⟩ ↦ (hA.still i hi).2.2 (e ▸ hpsR q hq')
      · have hl := own_live hk (hsub r hr)
        have hse := own_seen H hA hk (hsub r hr) le_rfl hl.2.2.2.2.1
        exact Fragment.apart_of_disjoint (by omega) hl.2.2.2.2.1 hfw hl.2.1 fun q hq hq' ↦ (hin hq).elim (hse.stack q hq') fun ⟨i, hi, e⟩ ↦ hse.args i hi (e ▸ hq')
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Fragment.apart_of_disjoint hc0 hp0 hcw hpw fun q hq hq' ↦ (hrc.free q ⟨_, List.mem_singleton_self _, hq⟩).2.1 ⟨_, List.mem_append_right _ List.mem_cons_self, hq'⟩
      · have hl := own_live hk (hsub r hr)
        exact Fragment.apart_of_disjoint hc0 hl.2.2.2.2.1 hcw hl.2.1 fun q hq hq' ↦ hroOwn r (hsub r hr) q hq' hq
    · have hl := own_live hk (hsub r hr)
      exact Fragment.apart_of_disjoint hp0 hl.2.2.2.2.1 hpw hl.2.1 fun q hq hq' ↦ hk.own_ps H (hsub r hr) hq' hq

/-- **After a `send` or an `add_scalar` of `bs`**, called from the body with the blocks `R` held beside the `ProverState`'s: the proof is longer by `bs`, in a buffer that may be new, and the sponge is `sp`. The frame and the blocks `R` are the same. -/
theorem Body.sentBack {Sr : Nat} (hE : AtEntry c) (h : Body c σ' lines (psBlocks c pv ++ R) 8 m) (hS : 2512 ≤ c.S) (hSr : Sr + (2456 + 8) ≤ c.S) (hdi : reg m .rdi = balancePs c.m0) (hg : sp.ground = none)
    (hp : ProverAsm.Statement.TranscriptTier.ProofGrown c.rt Sr σ' (reg m .rdi) { c.a.ps.heap with proof := pv } (fun _ ↦ False) sp (c.a.ps.proof ++ bytes ++ bs) c.a.ps.openings m m') (hh : HoleKept m m') (hsp : rspOf m' = rspOf m + 8#64) :
    ∃ pv' σ'', Body c σ'' lines (psBlocks c pv' ++ R) 0 m' ∧ Sent c pv' sp (bytes ++ bs) σ'' m' ∧ Stay c [] R m m' ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have H := hE.home
  have hA := hE.args
  have hk := h.call
  obtain ⟨σ'', pv', hr, hps, hl, hmv, hno, -, hdf⟩ := hp
  rw [hdi] at hr hps hno
  have hps' := hps
  rw [List.append_assoc] at hps
  have hmem : ∀ b, b ∈ psBlocks c pv ++ R ↔ b ∈ pv.block 1 ∨ b ∈ psRest c ++ R := fun b ↦ by rw [psBlocks_eq]; simp only [List.mem_append]; tauto
  have hnd := ProverAsm.Whir.Open.own_nodup hk
  rw [psBlocks_eq, List.append_assoc] at hnd
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
  have hin : ∀ b ∈ pv.block 1, b ∈ psBlocks c pv ++ R := fun b hb ↦ (hmem b).mpr (.inl hb)
  -- What the call writes of the caller's.
  have hG : ∀ q, (InRange (balancePs c.m0) ProverAsm.Statement.TranscriptTier.psSize q ∨ InRegions (pv.block 1) q ∨ False) → Mine c.S (balancePs c.m0) (psBlocks c pv ++ R) c.m0 q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩ | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr ⟨b, hin b hb, hq⟩)
    · exact hq.elim
  -- A new block's bytes.
  have hnew : ∀ b ∈ pv'.block 1, b ∈ pv.block 1 ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (pv.block 1) q := fun b hb ↦ hmv.elim (fun he ↦ .inl (he ▸ hb)) fun hx ↦ .inr fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    exact ((hx b hb).2.2 i hi).1
  have fresh : ∀ b ∈ pv'.block 1, b ∉ psRest c ++ R := fun b hb hb' ↦ by
    have ho := (hmem b).mpr (.inr hb')
    rcases hnew b hb with hx | hx
    · exact n3 b hx b hb' rfl
    · have hlv := own_live hk ho
      have hq : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact hlv.2.2.2.2.1
      rcases hx b.1 hq with hx | hx | ⟨b', hb'', hq'⟩
      · exact hk.own_rt ho hq (.inl hx)
      · exact hk.own_rt ho hq (.inr (.inl hx))
      · have e := own_eq hk ho (hin b' hb'') hq hq'
        exact n3 b' hb'' b' (e ▸ hb') rfl
  have hn' : (pv'.block 1).Nodup := by
    unfold VecHdr.block
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  have hsp' : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  refine ⟨pv', σ'', h.rtCall hE hSr hr hh hsp' hdf hl (fun b hb ↦ .inl (hin b hb)) hG (fun q hq ho ↦ ?_) (fun q hq ↦ hq) (fun b hb ↦ (hnew b hb).imp_left (hin b)) (fun b hb ↦ ?_) ?_, ⟨hg, hps⟩,
    ⟨frSame_rt H hA hk hSr hr fun o ho hq ↦ ?_, ownSame_rt H hk (by omega) hSr hr (fun b hb ↦ (hmem b).mpr (.inr (List.mem_append_right _ hb))) fun b hb q hq hq' ↦ ?_⟩, hr.1.1⟩
  · rcases hq with hq | hq | hq
    · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, hq⟩)
    · exact hq
    · exact hq.elim
  · rw [psBlocks_eq, List.append_assoc] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inr hb
    · exact .inl ⟨(hmem b).mpr (.inr hb), fun hx ↦ n3 b hx b hb rfl⟩
  · rw [psBlocks_eq, List.append_assoc]
    exact nodup_new hn' n2 fresh
  · have hst := (slot_cases H hA (F := 2456) (by omega) ho).1
    rcases hG _ hq with ⟨hs, -⟩ | hs | ⟨b, hb, hs⟩
    · exact (hst.2.2 (by
        rcases hq with hq | ⟨b, hb, hq⟩ | hq
        · exact ⟨_, List.mem_cons_self, hq⟩
        · exact ((hk.own_src (hin b hb) hq).elim hst.1 fun ⟨r, hr, hx⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hx⟩).elim
        · exact hq.elim)).elim
    · exact (hst.2.2 ⟨_, List.mem_cons_self, hs⟩).elim
    · exact ((hk.own_src hb hs).elim hst.1 fun ⟨r, hr, hx⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hx⟩).elim
  · have ho := (hmem b).mpr (.inr (List.mem_append_right _ hb))
    rcases hq' with hq' | ⟨b', hb', hq'⟩ | hq'
    · exact hk.own_ps H ho hq hq'
    · have e := own_eq hk ho (hin b' hb') hq hq'
      exact n3 b' hb' b' (e ▸ List.mem_append_right _ hb) rfl
    · exact hq'

#guard_axioms Body.site
#guard_axioms Body.sentBack

end

end ProverAsm.Bus.X64.Balance.CutState
