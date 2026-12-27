module

public import ProverAsm.Commit.X64.Keep.SegCont
public import ProverAsm.Runtime.MerkleInst.Segments
import ProverAsm.Heavy

/-!
# `absorb`'s precondition at a sink call that finds the flags allocated and no block begun

`apreW_of_sinkCall` takes a call whose memory represents a configuration (`Rep`). Another call can allocate the flags
before any claim. Then memory is `Pub`, which `Rep` excludes. This module gives the same result for either memory
(`RepP`).

- `pub_setFlag`: from `Pub`, memory with one flag set represents (`Rep`) the same builder, that flag's block begun.
  `pub_flagged`: so memory that differs from `Pub`'s in one byte of `Arena` has `Rep`, the sink's invariant and the same
  header words. The proofs for `Rep` give the builder and the regions through it.
- `flagsAtW_of_pub`, `builderAt_of_pub`, `regions_of_pub`, `apreW_of_pubCall`: for `Pub`, what `flagsAtW_of_rep`,
  `builderAt_of_rep`, `regions_of_rep` and `apreW_of_call` give for `Rep`.
- `readJobP`: `readJob` with the precondition `MerklePreP` for `MerklePre`.
- `apreW_of_sinkCallP`: `apreW_of_sinkCall` for a call of `readJobP`.
- `claim_warmP`: from such a call with the flags allocated, the run to the claim's `xchgb` or a stop.

Not here: `ClaimImage` from a call of `readJobP`, the model's state along the run, and other calls' steps.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW FlagsAtW builderAt_transport)

@[expose] public section

/-! ## `Pub` next to `Rep` -/

section
variable {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d0 d : DataMem} {ls : Claim → MLoc}
  {x : MerkleConf} {ups : List (BitVec 64)}

/-- The builder's size and cut, and a run that reaches the configuration. -/
theorem pub_run {f0 : Nat} {s : DataMem × (Claim → MLoc)} (hP : Pub cx p np uptr N cut d0 Arena Free f0 s x) :
    x.1.numLeaves = N ∧ x.1.cut = cut ∧ ∃ B0 C B φ, cx.Run x B0 C B φ := by
  obtain ⟨_, _, _, _, hR, _⟩ := hP
  exact ⟨hR.1.numLeaves_eq, hR.1.cut_eq, hR.2.2.2.2.2⟩

/-- **From `Pub`, memory with flag `t` set represents the same builder**, block `t` begun: the claim's step of `t`
(`pub_cstep`) writes the flag alone and leaves the builder. -/
theorem pub_setFlag (hL : Layout p np uptr N cut Arena Free) (hF : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (d, ls) x) {t : Nat} (ht : t < cx.G0) :
    ∃ (ls' : Claim → MLoc) (pcs : Nat → AbsorbPc),
      Rep cx p np uptr N cut d0 Arena Free 0 (setFlag p d t, ls') (x.1, pcs) := by
  have hc : t ∈ Ctx.claimBlocks 0 (blockClaim t) := by
    rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _
  have ho : OnceDone p d := (pub_facts hL hP).1
  have hlen : flagsLen p d = cx.G0 := (pub_facts hL hP).2.1
  have hin : FlagsIn p Arena d := (pub_facts hL hP).2.2.1
  have hz : d.get? (flagsPtr p d + BitVec.ofNat 64 t) = some 0 := (pub_facts hL hP).2.2.2.1 t ht
  have hnone : ls (blockClaim t) t = none := pub_free hL hP (blockClaim t) ht
  have hbyte : flagByte p d t = 0 := by unfold flagByte; rw [hz]; rfl
  have hskip : ¬ Skip cx p Arena d t := by
    rintro (h | ⟨-, h | h⟩)
    · omega
    · exact h hbyte
    · exact h ⟨hin, hlen⟩
  -- the step's memory
  have he : (cstep cx p np uptr N cut Arena (fun _ ↦ 0#64) (blockClaim t) t (d, ls (blockClaim t))).1 =
      setFlag p d t :=
    (congrArg Prod.fst (cstep_claim (s := (d, ls (blockClaim t))) hnone hskip)).trans (by
      show claimMem cx p (fun _ ↦ 0#64) d t = _
      unfold claimMem; rw [ite_eq_left ho])
  -- the step's configuration
  obtain ⟨-, -, B0, C, B, φ, hrun⟩ := pub_run hP
  have hx := Ctx.advStep_start (fresh_of_run hrun ht ((pub_facts hL hP).2.2.2.2 t ht))
  have hR := pub_cstep (a := 0#64) hL hF hc ht hP
  rw [hx] at hR
  have key : ∀ (s : DataMem × (Claim → MLoc)) (y : MerkleConf), Rep cx p np uptr N cut d0 Arena Free 0 s y →
      s.1 = setFlag p d t → Rep cx p np uptr N cut d0 Arena Free 0 (setFlag p d t, s.2) y := by
    rintro ⟨d', l'⟩ y h (e : d' = setFlag p d t)
    subst e
    exact h
  exact ⟨_, _, key _ _ hR he⟩

/-- **Next to `Pub`'s memory `d` there is one that has `Rep`**, of the same builder: `D` meets the sink's invariant,
has the same flags' block, and agrees with `d` off `Arena`. -/
theorem pub_flagged (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh tabs Arena Free d)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (d, ls) x) :
    ∃ (D : DataMem) (ls' : Claim → MLoc) (pcs : Nat → AbsorbPc),
      Rep cx p np uptr N cut d0 Arena Free 0 (D, ls') (x.1, pcs) ∧
      MerkleInv p np up uptr N cut lh tabs Arena Free D ∧ OnceDone p D ∧ flagsPtr p D = flagsPtr p d ∧
      flagsLen p D = flagsLen p d ∧ ∀ q, ¬ Arena q → D.get? q = d.get? q := by
  have h0 : 0 < cx.G0 := Nat.two_pow_pos _
  have hF : ∀ q, InBuilder np uptr N cut q → ¬ Free q :=
    fun q hq ↦ (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1
  obtain ⟨ls', pcs, hR⟩ := pub_setFlag hL hF hP h0
  have ho : OnceDone p d := (pub_facts hL hP).1
  have hlen : flagsLen p d = cx.G0 := (pub_facts hL hP).2.1
  have hin : FlagsIn p Arena d := (pub_facts hL hP).2.2.1
  have ha : Arena (flagsPtr p d + BitVec.ofNat 64 0) := hin.2 0 (by rw [hlen]; exact h0)
  have hs : ∀ q, ¬ Arena q → (setFlag p d 0).get? q = d.get? q := fun q hq ↦ by
    have hne : ¬ (q - (flagsPtr p d + BitVec.ofNat 64 0)).toNat < 1 := fun h ↦
      hq (by rw [eq_of_sub_lt_one h]; exact ha)
    rw [setFlag_get, ite_eq_right hne]
  obtain ⟨o, pe, le, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := d) (d' := setFlag p d 0)
    fun i hi ↦ hs _ (hL.hdr i hi).2.1
  have hk : Kept d (setFlag p d 0) := by unfold setFlag; exact kept_writeBytes _ _ _ _
  exact ⟨setFlag p d 0, ls', pcs, hR, inv_of_read hI hk fun q hq ↦ hs q (hI.1 q (merkleRead_own hq)).1, o.mpr ho,
    pe, le, hs⟩

/-- With the flags allocated, `flagsOf` is their block. -/
theorem flagsOf_done (ho : OnceDone p d) : flagsOf p d = some (flagsPtr p d, flagsLen p d) := by
  unfold flagsOf; exact ite_eq_left ho

/-- **The flags of `Pub`'s memory**, as `FlagsAtW` states them: allocated, no block done. -/
theorem flagsAtW_of_pub (hL : Layout p np uptr N cut Arena Free)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (d, ls) x) :
    FlagsAtW d x.1 (flagsOf p d) (flagsDone p d) := by
  obtain ⟨-, -, B0, C, B, φ, hrun⟩ := pub_run hP
  have hinv := hrun.inv
  have ho : OnceDone p d := (pub_facts hL hP).1
  have hlen : flagsLen p d = cx.G0 := (pub_facts hL hP).2.1
  refine ⟨hinv.cut ▸ cx.sh.c_le, ?_⟩
  rw [flagsOf_done ho]
  refine ⟨cx.sh.b, ?_, hinv.cut ▸ cx.sh.c_le_b, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rw [hlen, G0_mul, hinv.numLeaves]
  · have e : d.get? (flagsPtr p d + BitVec.ofNat 64 g) = some 0 :=
      (pub_facts hL hP).2.2.2.1 g (by rw [← hlen]; exact hg)
    have hb : flagByte p d g = 0 := by unfold flagByte; rw [e]; rfl
    have hd : flagsDone p d g = false := by simp [flagsDone, hb]
    exact e.trans (by simp [hd])
  · simp [flagsDone, Nat.not_lt.mpr hg]

/-- **`Pub`'s memory holds `absorb`'s builder**, with the flags `flagsOf`: `builderAt_of_rep` for `Pub`. -/
theorem builderAt_of_pub (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh tabs Arena Free d)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (d, ls) x) (hlh : cx.lh = lh)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hu : ∀ j u, InUnits N j u → x.1.units j u < 2 ^ 64) :
    BuilderAt d p cx.sh.lanes x.1 np up ups (flagsOf p d) := by
  obtain ⟨D, ls', pcs, hR, hI', -, -, -, hs⟩ := pub_flagged hL hI hP
  obtain ⟨hn, hc, -⟩ := pub_run hP
  have ho : OnceDone p d := (pub_facts hL hP).1
  have hlf : flagsLen p d = cx.G0 := (pub_facts hL hP).2.1
  have hB : BuilderAt D p cx.sh.lanes x.1 np up ups (flagsOf p D) :=
    builderAt_of_rep (x := (x.1, pcs)) hL hI' hR hlh hlen huptr hu
  -- the two memories agree on the builder's regions, none of them in `Arena`
  have hag : ∀ a, InRegions (builderRegions p np up ups none x.1) a → d.get? a = D.get? a := by
    rintro a ⟨r, hr, ha⟩
    rw [builderRegions_eq hn hc hlen huptr, Option.toList_none, List.append_nil] at hr
    refine (hs a fun hA ↦ ?_).symm
    rcases merkleRegions_own hr ha with h | h
    · rw [eq_add_of_inRange h] at hA
      exact (hL.hdr _ h).2.1 hA
    · exact ((inv_nil hI).1 _ h).1 hA
  have hnp : (np, 32 * ((2 * x.1.numLeaves) >>> x.1.cut - 1)) ∈ builderRegions p np up ups none x.1 := by
    simp [builderRegions]
  -- the header's words
  have hw : ∀ o n, o + n ≤ mbBytes → WordAt d (p + BitVec.ofNat 64 o) n (wordOf d (p + BitVec.ofNat 64 o) n) :=
    fun o n hon ↦ ⟨fun i hi ↦ by rw [add_ofNat_add]; exact hI.mapped_hdr _ (by omega), rfl⟩
  have h64 : ∀ o, wordOf d (p + BitVec.ofNat 64 o) 8 < 2 ^ 64 :=
    fun o ↦ Nat.lt_of_lt_of_le (wordOf_lt_pow d _ 8) (by decide)
  have hol : OnceLockAt d (off p 288) (some (flagsPtr p d, flagsLen p d)) := by
    refine ⟨?_, ?_, ?_, fun i hi ↦ ?_⟩
    · have h := hw mbOnce 4 (by decide)
      rw [show wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0 from ho] at h
      unfold off
      rw [add_ofNat_add]
      exact h
    · have e : (flagsPtr p d).toNat = wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8 := by
        unfold flagsPtr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h64 _)]
      rw [e]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hw mbFlagsPtr 8 (by decide)) (h64 _)
    · unfold off
      rw [add_ofNat_add]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hw mbFlagsLen 8 (by decide)) (h64 _)
    · have e : d.get? (flagsPtr p d + BitVec.ofNat 64 i) = some 0 :=
        (pub_facts hL hP).2.2.2.1 i (by rw [← hlf]; exact hi)
      rw [e]; rfl
  rw [flagsOf_done ho]
  refine builderAt_transport hB rfl rfl rfl rfl rfl (fun i hi _ ↦ (hs _ (hL.hdr i hi).2.1).symm)
    (fun a ⟨r, hr, ha⟩ _ ↦ hag a ⟨r, List.mem_of_mem_tail (List.mem_of_mem_tail hr), ha⟩) (fun _ ↦ ?_)
    (nodes_agree hB fun a ha ↦ hag a ⟨_, hnp, ha⟩) hol
  rw [hn, hc]
  exact hI.mapped_nodes

end

/-! ## `absorb`'s precondition from `Pub` -/

section
variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {cx : Ctx} {p np up : BitVec 64}
  {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {Arena Free : BitVec 64 → Prop} {d0 : DataMem}
  {ls : Claim → MLoc} {x : MerkleConf} {ups : List (BitVec 64)} {xs : List K} {sb : List UInt8}

/-- **`absorb`'s regions at `Pub`'s memory**: `regions_of_rep` for `Pub`, whose flags are allocated. -/
theorem regions_of_pub (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free m.dmem)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (m.dmem, ls) x) (hsb : sb.length = 8)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hown : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb), ∀ q, InRange r.1 r.2 q → Safe σ m S q)
    (hfl : ∀ i < flagsLen p m.dmem, Safe σ m S (flagsPtr p m.dmem + BitVec.ofNat 64 i)) (hxs : 0 < xs.length)
    (hrows : OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
      GotApart (reg m .rdx) (8 * xs.length))
    (hrb : ∀ i < 8 * xs.length, ¬ (InRange p mbBytes (off (reg m .rdx) i) ∨
      MerkleOwn p np up uptr N cut (absorbTabs sb) (off (reg m .rdx) i)) ∧
      ¬ InRange (flagsPtr p m.dmem) (flagsLen p m.dmem) (off (reg m .rdx) i)) :
    Regions σ m S ((reg m .rdx, 8 * xs.length) :: builderRegions p np up ups (flagsOf p m.dmem) x.1 ++
      ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) := by
  obtain ⟨D, ls', pcs, hR, hI', ho, hp, hl, -⟩ := pub_flagged hL hI hP
  have hod : OnceDone p m.dmem := (pub_facts hL hP).1
  have hfo : flagsOf p m.dmem = flagsOf p D := by rw [flagsOf_done hod, flagsOf_done ho, hp, hl]
  rw [← hp, ← hl] at hfl hrb
  rw [hfo]
  -- the regions read of the state only its registers
  exact regions_of_rep (m := { m with dmem := D }) (σ := σ) (S := S) (x := (x.1, pcs)) (xs := xs) hL hI' hR hsb hlen
    huptr hown (fun _ ↦ hfl) hxs hrows fun i hi ↦ ⟨(hrb i hi).1, fun h ↦ (hrb i hi).2 h.2⟩

/-- **`absorb`'s precondition at a sink call from `Pub`'s memory**: `apreW_of_call` for `Pub`, whose flags are
allocated, so their block is one of the job's heap (`hHf`) off the call's stack (`hfS`). -/
theorem apreW_of_pubCall {rt : Runtime} {sink : Sink} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {first : Nat} {m1 : MachineData}
    (hc : SinkCallAt rt S sink J H σ first xs m) (ht : ProverAsm.Commit.X64.Keep.Sink.Tail m m1) (hp : reg m1 .rdi = p)
    (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free m.dmem)
    (hP : Pub cx p np uptr N cut d0 Arena Free 0 (m.dmem, ls) x) (hlh : cx.lh = lh) (hleaf : LeafOk lh)
    (hsb : sb.length = 8) (hvt : BytesAt m.dmem claimOnceSlot.1 sb → ClaimOnceVtableAt m.dmem)
    (halign : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hu : ∀ j u, InUnits N j u → x.1.units j u < 2 ^ 64)
    (hJ : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np up uptr N cut (absorbTabs sb) q → J q)
    (hHb : ∀ r ∈ (merkleRegions p np up uptr N cut []).tail, r ∈ H m.dmem)
    (hHf : (flagsPtr p m.dmem, flagsLen p m.dmem) ∈ H m.dmem)
    (hfS : ∀ i < flagsLen p m.dmem, ¬ scratchRet m S (flagsPtr p m.dmem + BitVec.ofNat 64 i))
    (hfirst : first ≤ N) (hxs : 0 < xs.length) (hxs63 : 8 * xs.length < 2 ^ 63)
    (herr : OnceErrnoOk S m (off p 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)) :
    AbsorbPreW rt S cx.sh.lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1 := by
  obtain ⟨hrt, -, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH⟩ := hc
  obtain ⟨hd, hdf1, -, hregs⟩ := ht
  have hrsp : rspOf m1 = rspOf m := by unfold rspOf; exact hregs .rsp (by decide)
  have hrdx : reg m1 .rdx = reg m .rdx := hregs .rdx (by decide)
  have hsr : ∀ q, scratchRet m1 S q ↔ scratchRet m S q := fun q ↦ by unfold scratchRet; rw [hrsp]
  obtain ⟨hn, hcut, B0, C, B, φ, hrun⟩ := pub_run hP
  have ho : OnceDone p m.dmem := (pub_facts hL hP).1
  have hown := hI.1
  have hbytes := hI.2.2.2.1
  have hnw := hI.2.2.2.2.1
  have hrt1 := rtPre_congr hrt hrsp hd
  -- the call's bytes: the job's are off the stack, none of the runtime's, apart from its GOT slots
  have hsafeJ : ∀ q, J q → Safe σ m1 S q := fun q hq ↦
    ⟨fun h ↦ hsJ q ((hsr q).mp h) hq, (hJo q hq).1, (hJo q hq).2⟩
  have hsafe : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb), ∀ q, InRange r.1 r.2 q → Safe σ m1 S q :=
    fun r hr q hq ↦ hsafeJ q (hJ q (merkleRegions_own hr hq))
  -- the flags: a live block, off the stack
  have hfl : ∀ i < flagsLen p m.dmem, Safe σ m1 S (flagsPtr p m.dmem + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hlive := hHl _ hHf
    refine ⟨fun h ↦ hfS i hi ((hsr _).mp h), hrt.2.2.1.1 _ hlive i hi, fun l hl k hk hq ↦ ?_⟩
    exact hrt.2.2.2.2.1.2.1 _ hlive l hl k hk (InRange.of_off (hrt.2.2.1.2.2 _ hlive).2.1 (by omega) hq)
  have hregs' := regions_of_pub (m := m1) (σ := σ) (S := S) (xs := xs) hL (by rw [hd]; exact hI)
    (by rw [hd]; exact hP) hsb hlen huptr hsafe (by rw [hd]; exact hfl) hxs
    ⟨by unfold OffStack; rw [hrsp, hrdx]; exact hoff, by rw [hrdx]; exact hrown, by rw [hrdx]; exact hrgot⟩
    fun i hi ↦ by
      rw [hrdx, hd]
      exact ⟨fun h ↦ hrJ i hi (hJ _ h), fun h ↦ hrH.1 i hi _ hHf h⟩
  rw [hd] at hregs'
  subst hp
  have hT : ∀ t ∈ absorbTables, ((Kraken.label! t.1).toBitVec, t.2) ∈ absorbTabs sb := fun t ht ↦
    List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hTr : ∀ t ∈ absorbTabs sb, (t.1, t.2.length) ∈ merkleRegions (reg m1 .rdi) np up uptr N cut (absorbTabs sb) :=
    fun t ht ↦ by
      rw [merkleRegions_append]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine ⟨hrt1, hdf1.trans hdf, by rw [hrsp]; exact hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxs63, ?_, ?_, hregs',
    ⟨⟨by rw [hd]; exact herr.1.1.1, herr.1.1.2.1, fun i hi hs ↦ herr.1.1.2.2 i hi ((hsr _).mp hs)⟩, herr.1.2⟩, herr.2⟩
  · rw [hd]; exact builderAt_of_pub hL hI hP hlh hlen huptr hu
  · rw [hd]; exact hI.mapped_hdr
  · rw [hd]; exact flagsAtW_of_pub hL hP
  · rw [hrun.inv.leaves, hlh]; exact hleaf
  · intro r hr _
    refine hHl r ?_
    rw [builderRegions_eq hn hcut hlen huptr] at hr
    rw [show merkleRegions (reg m1 .rdi) np up uptr N cut [] = (reg m1 .rdi, mbBytes) ::
      (merkleRegions (reg m1 .rdi) np up uptr N cut []).tail from rfl, List.cons_append, List.tail_cons,
      List.mem_append] at hr
    rcases hr with hr | hr
    · exact hHb r hr
    · rw [flagsOf_done ho] at hr
      obtain rfl := List.mem_singleton.mp hr
      exact hHf
  · rw [show reg m1 .rsi = reg m .rsi from hregs .rsi (by decide)]; exact hrsi
  · rw [hn]; exact hfirst
  · rw [show reg m1 .rcx = reg m .rcx from hregs .rcx (by decide)]; exact hrcx
  · rw [hrdx, hd]; exact hks
  · intro t ht
    have hr := hTr _ (hT t ht)
    have hpos := absorbTabs_pos hsb _ (hT t ht)
    refine ⟨⟨by rw [hd]; exact hbytes _ (hT t ht), halign t ht⟩, fun i hi ↦ ?_, hnw _ hr,
      (region_of_safe hpos (hnw _ hr) fun i hi ↦ hsafe _ hr _ (Runtime.inRange_add hi)).1.2⟩
    rw [hd]
    exact (hown _ (.inr (.inr (.inr (.inr ⟨_, hT t ht, Runtime.inRange_add hi⟩))))).2.2.2
  · rw [hd]; exact hvt (hbytes _ (List.mem_append_right _ List.mem_cons_self))

end

/-! ## A call of the sink -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins}

/-- **The Merkle sink's job at the pins with the read bytes and the flags' publication apart**: `readJob` with the
precondition `MerklePreP`, which also admits memory with the flags allocated and no block begun. -/
noncomputable abbrev readJobP (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) : SinkJob :=
  merkleJob (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (merkleEff cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) a)
    (MerklePreP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepBlk T m0 msg))

/-- **`absorb`'s precondition at a call of the sink, the flags' publication apart**: `apreW_of_sinkCall` for a call of
`readJobP`. Memory at the entry represents a configuration, or the flags are allocated and no block is begun. The
configuration's builder and the flags in memory meet `AbsorbPreW`, and the call's block has not begun. -/
theorem apreW_of_sinkCallP (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat}
    {xs : List K} {sb : List UInt8} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hI : ClaimImage σ0 T sc lanes m0 pin Ss σ xs sb m) :
    ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
        (flagsDone (frameAt m0 1344) m.dmem) first xs m1 := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, ⟨hxs, d0, x, hRP, hst, hout⟩, hD, hfit, hdf, hal, hsJ, hJo, hHl, hoff,
    hrown, hrgot, hrJ, hrH, hfr, hHS⟩ := hpre
  rcases hRP with hR | hP
  · -- memory represents the configuration: the call is one of `readJob`
    have hpre' : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344)) σ k first xs m :=
      ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, ⟨hxs, d0, x, hR, hst, hout⟩, hD, hfit, hdf, hal, hsJ, hJo, hHl, hoff, hrown,
        hrgot, hrJ, hrH, hfr, hHS⟩
    obtain ⟨d1, y, hRy, hy, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre') hI
    exact ⟨d1, y, .inl hRy, hy, hA⟩
  refine ⟨d0, x, .inr hP, hst, fun m1 ht => ?_⟩
  have hL := layout_of_pin h hS hps
  have ho : OnceDone (frameAt m0 1344) m.dmem := (pub_facts hL hP).1
  have hInv0 := inv_nil hInv
  have hups := ups_of_pin hps
  obtain ⟨-, -, -, h8, -, -, -⟩ := plan_vals h
  have hlen : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by rw [hxs]; simp [keepBlk, blockRows]
  have hfirst : first ≤ 2 ^ codeLogOf m0 := by
    have h1 := hfit.2.2.1
    rw [inv_leaves hInv0] at h1
    exact Nat.le_trans (Nat.le_add_right _ _) h1
  have hInvA := merkleInv_tabs hInv0 (fun t h => ⟨(hI.tab t h).1, (hI.tab t h).2.1, fun q hq =>
    ⟨((hI.tab t h).2.2 q hq).1, ((hI.tab t h).2.2 q hq).2.1⟩⟩) hI.tabs hI.tabB
  -- a byte of the builder's blocks is the job's
  have hB : ∀ r ∈ (pinRegions lanes m0 pin).tail, ∀ q, InRange r.1 r.2 q → keepJ m0 lanes pin q :=
    fun r hr q hq => keepJ_region (List.mem_of_mem_tail hr) hq
  -- the call with the tables among the job's bytes and the builder's blocks in its heap
  have hc : SinkCallAt rt Ss (keepSink m0)
      (fun q => keepJ m0 lanes pin q ∨ ∃ t ∈ absorbTabs sb, InRange t.1 t.2.length q)
      (fun d => merkleHeap (frameAt m0 1344) d ++ (pinRegions lanes m0 pin).tail) σ first xs m := by
    refine ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, fun p hp hj => ?_, fun p hj => ?_, fun b hb => ?_, hoff, hrown, hrgot,
      fun i hi hj => ?_, fun i hi b hb hq => ?_, fun b hb p hp hs => ?_⟩
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hsJ p hp (readJ_of_keepJ hj)
      · exact ((hI.tab t h).2.2 p hq).2.2.1.1 hp
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hJo p (readJ_of_keepJ hj)
      · exact ((hI.tab t h).2.2 p hq).2.2.1.2
    · rcases List.mem_append.mp hb with hb | hb
      · exact hHl b hb
      · exact hI.live b hb
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hrJ i hi (readJ_of_keepJ hj)
      · exact ((hI.tab t h).2.2 _ hq).2.2.2 (Runtime.inRange_add hi)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hrH i hi b hb hq
      · exact hrJ i hi (readJ_of_keepJ (hB b hb _ hq))
    · rcases List.mem_append.mp hb with hb | hb
      · exact hHS b hb p hp hs
      · exact hsJ p hs (readJ_of_keepJ (hB b hb p hp))
  have hp1 : reg m1 .rdi = frameAt m0 1344 := by
    rw [ht.2.2.1, show reg m .rdi = frameAt m0 296 from hrdi]
    exact hI.env
  obtain ⟨-, -, B0, C, B, φ, hrun⟩ := pub_run hP
  rw [← hcx.hl]
  refine apreW_of_pubCall hc ht hp1 hL hInvA hP hcx.hlh (leafOk_builder0 h) hI.sbl (fun _ => hI.vt)
    hI.align hups.1 hups.2 (fun j u _ => units_lt_of_run hrun j u) (fun q hq => ?_)
    (fun r hr => List.mem_append_right _ hr) (List.mem_append_left _ (mem_merkleHeap ho))
    (fun i hi hs => hHS _ (mem_merkleHeap ho) _ (Runtime.inRange_add hi) hs) hfirst ?_ ?_ hI.errno
  · rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (merkleJ_hdr ⟨_, hq, eq_add_of_inRange hq⟩)
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
    · exact .inr hq
  · rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  · rw [hlen]; exact blockWords_lt h

/-- **A call that finds the flags allocated**, by a claim or by another call's allocation alone, gets from the closure's
entry to its claim's `xchgb` or a stop, by the program's own instructions, without `Once::call`, writing only the call's
stack: `claim_warm` from `apreW_of_sinkCallP`. -/
theorem claim_warmP {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} (hSs : Absorb.fsz ≤ Ss) {σ : RtState}
    {k first : Nat} {xs : List K} {sb : List UInt8} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hI : ClaimImage σ0 T sc lanes m0 pin Ss σ xs sb m) (hwarm : OnceDone (frameAt m0 1344) m.dmem) :
    ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      Eventually (step1Acc (prefixRd Ss m) (scratchRet m Ss) Host.exe)
        (fun s ↦ AtStop s ∨ ClaimAt rt Ss σ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
          (flagsDone (frameAt m0 1344) m.dmem) first xs ka m s)
        ⟨m, (keepSink m0).entry⟩ := by
  obtain ⟨d0, x, hR, hst, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  exact ⟨d0, x, hR, hst, claim_warm hpc (hpc.label (j := 0) rfl) hpa hpre.1.1 (by rw [hrdi]; exact hI.envm)
    (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hSs (by rw [hword]; exact hwarm)⟩

end

end

#guard_axioms pub_setFlag
#guard_axioms pub_flagged
#guard_axioms flagsAtW_of_pub
#guard_axioms builderAt_of_pub
#guard_axioms regions_of_pub
#guard_axioms apreW_of_pubCall
#guard_axioms apreW_of_sinkCallP
#guard_axioms claim_warmP

end ProverAsm.Commit.X64.Keep
