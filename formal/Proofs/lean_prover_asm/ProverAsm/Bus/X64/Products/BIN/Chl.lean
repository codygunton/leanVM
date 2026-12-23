module

public import ProverAsm.Bus.X64.Products.BIN.Push

/-!
# `gkr::prove_products_with`: the binary layer's challenge

After the six pushes (at the last push's count's load, `(BIN.P 5).pdC`) the code draws the challenge
`y` into `672(%rsp)`, as `λ` is drawn: with a challenge grounded it zeroes the tag and copies the
ground's 24 bytes (`pd5_chl`), else it zeroes the tag and calls `duplex(672(%rsp), ps)`
(`pd5_chl_dx`). Both reach `BIN.chl` with `PChl`: what remains of `productsA` the walk from `D - 1`
at the point `[y]`, `y` the draw's (`sampled`), its limbs ghosts 178 to 180.

- `ground_esAt`: a grounded challenge's 24 bytes, 8 bytes into the sponge;
- `load_limb_off`: a limb's load `o` bytes into a region;
- `gC_chl`, `gC_chl_keep`: the ghosts after the challenge's `duplex`.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexSym duplexStack duplexed)
open ProverAsm.Statement.Transcript (sampled)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **At `BIN.chl`**, the challenge drawn from the sponge `sp`, the bytes `bytes` sent: `PR` with the
walk from `D - 1` at the point `[y]` left and the `ProverState` holding the draw's sponge, `BinL`, the
challenge's limbs ghosts 178 to 180. -/
def PChl [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a (a.D - 1) ⟨binVals a (sampled sp).1, [(sampled sp).1]⟩)
      (sampled sp).2 bytes (sampled sp).2 g d ∧
    BinL a g ∧ XLanes (sampled sp).1 178 g

/-- The grounded challenge's edge. -/
abbrev chlσ : List (Nat × Sym) := [(178, .load (own 0) 8 8), (179, .load (own 0) 16 8), (180, .load (own 0) 24 8)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
theorem chlσ_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 178 ∨ 180 < j) : gOf chlσ env j = env.vars j := by
  have e : chlσ.lookup j = none := by
    simp only [List.lookup]
    rcases h with h | h <;>
      simp [show (j == 178) = false by simp; omega, show (j == 179) = false by simp; omega,
        show (j == 180) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
theorem chlσ_sv (j : Fin 3) : sv chlσ (178 + j.val) = .load (own 0) (8 + 8 * j.val) 8 := by
  fin_cases j <;> rfl

omit [Host] in
/-- **A grounded challenge's bytes**: 8 bytes into the sponge's state, after the tag. -/
theorem ground_esAt {d : DataMem} {p : BitVec 64} {sp : Sponge} {c : E} (h : TranscriptTier.FsAt d p sp)
    (hc : sp.ground = some c) (hnw : NoWrap (p + 8#64) 24) : EsAt d (p + 8#64) [c] := by
  obtain ⟨B, ⟨-, spare, -, rfl⟩, hat⟩ := h
  rw [hc, NativeProver.Transcript.groundBytes_some] at hat
  refine ⟨by simpa using hnw, ?_⟩
  rw [LayoutTables.flatMap_one]
  intro i hi
  have hi' : i < 24 := by rwa [LayoutTables.E_toBytes_length] at hi
  have hw : (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64)).length = 8 := by decide
  have h8 := hat (8 + i) (by simp only [List.length_append, hw, LayoutTables.E_toBytes_length]; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h8
  rw [h8, List.getElem_append_left (by simp only [List.length_append, hw, LayoutTables.E_toBytes_length]; omega),
    List.getElem_append_left (by simp only [List.length_append, hw, LayoutTables.E_toBytes_length]; omega),
    List.getElem_append_right (by rw [hw]; omega)]
  simp only [hw, Nat.add_sub_cancel_left]

omit [Host] in
/-- **A limb's load `o` bytes into a region**, the `E` there. -/
theorem load_limb_off [Kraken.Labels] {env : Env} {r o : Nat} {p : BitVec 64} {x : E}
    (hb : env.base r + BitVec.ofNat 64 o = p) (hx : EsAt env.mem0 p [x]) (j : Fin 3) :
    env.load r (o + 8 * j.val) 8 = (x.limb j).lane.toBitVec := by
  rw [← LayoutTables.ofNat_toNat]
  refine LayoutTables.load_of_bytes fun i hi => ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb]
  exact bytes_of_usizeAt (LayoutTables.esAt_limb hx j) i hi

omit [Host] in
theorem gC_chl_keep [Kraken.Labels] {env : Env} {d2 : MachineData} {j : Nat} (h : j < 178 ∨ 180 < j) :
    gC [] [] BIN.chlM env d2 j = env.vars j := by
  have e1 : (178 == j) = false := by simp; omega
  have e2 : (179 == j) = false := by simp; omega
  have e3 : (180 == j) = false := by simp; omega
  simp [gC, BIN.chlM, sv, e1, e2, e3, Sym.eval]

omit [Host] in
theorem gC_chl [Kraken.Labels] {env : Env} {d2 : MachineData} (j : Fin 3) :
    gC [] [] BIN.chlM env d2 (178 + j.val) = word d2.dmem (env.base 8 + BitVec.ofNat 64 (672 + 8 * j.val)) := by
  fin_cases j <;> rfl

/-- **`pd5 → chl`**, a challenge grounded: taken (the tag zeroed, its 24 bytes copied to 672), at
`BIN.chl` with the challenge drawn. -/
theorem pd5_chl (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P 5).pdC
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a (afterKids a) sp bytes sp g d ∧ BinL a g) g st)
    (hm : Match ((BIN.P 5).pdC.envAt k g st.data) BIN.wkPd5.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.chl.i))
    (htag : (SBool.cmp .eq .W64 (.load (own 0) 0 8) (.lit 1)).not.eval ((BIN.P 5).pdC.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.chl
      (fun g d => Base m0 g d ∧ PChl rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d)
      (gOf (srcσ BIN.wkPd5.S1 BIN.σChl) ((BIN.P 5).pdC.envAt k g st.data)) st' := by
  obtain ⟨hok, hw, htag1, -⟩ := BIN.chlPd5
  rw [BIN.srcChl] at hok ⊢
  have hb := hA.p.1
  have hpr := hA.p.2.1
  have hfx := hA.fixed
  have hAs : Std (BIN.P 5).pdC := cut2_std
  have hBs : Std BIN.chl := cut2_std
  let env := (BIN.P 5).pdC.envAt k g st.data
  let g' := gOf chlσ env
  have hg : ∀ j, j < 178 ∨ 180 < j → g' j = g j := fun j h => chlσ_keep h
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show (BIN.P 5).pdC.rs[own 0]? = some (3, 288) from rfl)
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  /- the tag `1`: a challenge grounded -/
  obtain ⟨c, hc⟩ : ∃ c, sp.ground = some c := by
    cases hg : sp.ground with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      have hl := ProverAsm.Transcript.X64Tier.load_tag (env := env) (r := own 0)
        (by rw [Env.base_eq hreg0, h3]; exact hfs) hg
      simp only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_false', beq_iff_eq] at htag
      rw [show env.load (own 0) 0 8 = 0 from hl] at htag
      exact absurd htag (by decide)
  have hsm := NativeProver.Transcript.sampled_ground (sponge := sp) hc
  have hrest : Rest a (fromLayer a (a.D - 1) ⟨binVals a c, [c]⟩) { sp with ground := none } bytes := by
    have h := hpr.rest.sample
    rw [hsm] at h
    exact h
  /- the challenge's limbs: the ground's bytes -/
  have hes : EsAt st.data.dmem (reg m0 .rdx + 8#64) [c] := ground_esAt hfs hc (by
    unfold NoWrap
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega)]
    omega)
  have hlanes : XLanes c 178 g' := fun j => by
    show (sv chlσ (178 + j.val)).eval env = _
    rw [chlσ_sv j]
    exact load_limb_off (by rw [Env.base_eq hreg0, h3]) hes j
  have hfs1 := cut_untag rfl hfx hfs hm htag1
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR := lnLim_scratch (k := k) hpre hS hAs rfl hfx hb (d := st.data)
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.frame hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk (fun y h => (hR y h).imp_right (sponge_arg hpre)) (psHdr_not hpre hR) hrest
      (fun σ' hp => PsAt.frame hpre hp hso hk hR hfs1)
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [BIN.chl, BIN.cutB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)) ?_
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show (BIN.P 5).pdC.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := (BIN.P 5).pdC) hrb) (by decide)
  · unfold PChl
    rw [hsm]
    exact ⟨hpr', BinL.congr (fun j _ hj => hg j (by omega)) hA.p.2.2, hlanes⟩

/-- **`pd5 → chl`**, nothing grounded: the tag zeroed, the call of `duplex(672(%rsp), ps)`, back at
`BIN.chl` with the challenge drawn (`duplex`'s, at 672). -/
theorem pd5_chl_dx (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hSd : duplexStack + 3200 ≤ S) (hD : DuplexSpec)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (BIN.P 5).pdC
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a (afterKids a) sp bytes sp g d ∧ BinL a g) g st)
    (htag : (SBool.cmp .eq .W64 (.load (own 0) 0 8) (.lit 1)).not.eval ((BIN.P 5).pdC.envAt k g st.data) = true)
    (hm : Match ((BIN.P 5).pdC.envAt k g st.data) BIN.wkPd5.S0 st1.data)
    (hpc : Stop.Ok ((BIN.P 5).pdC.envAt k g st.data) k st1 (.call duplexSym BIN.chl.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.chl
      (fun g d => Base m0 g d ∧ PChl rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d)
      (gC [] [] BIN.chlM ((BIN.P 5).pdC.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨-, -, -, htag0, hcall, hw0, hrsp, hrdi, hrsi⟩ := BIN.chlPd5
  have hpr := hA.p.2.1
  have hfx := hA.fixed
  have hAs : Std (BIN.P 5).pdC := cut2_std
  let env := (BIN.P 5).pdC.envAt k g st.data
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  /- the tag not `1`: nothing grounded -/
  have hg : sp.ground = none := by
    cases hg : sp.ground with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨B, hB, hat⟩ := hfs
      obtain ⟨-, spare, -, rfl⟩ := hB
      rw [hg, NativeProver.Transcript.groundBytes_some] at hat
      have h1 : BytesAt env.mem0 (env.base (own 0) + BitVec.ofNat 64 0)
          (LeanVM.Protocol.KeccakHash.wordBytes 1) := fun i hi => by
        rw [Env.base_eq (regions_some (show (BIN.P 5).pdC.rs[own 0]? = some (3, 288) from rfl)), h3,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        show st.data.dmem.get? _ = _
        rw [hat i (by simp only [List.length_append] at hi ⊢; omega)]
        simp only [List.append_assoc]
        rw [List.getElem_append_left hi]
      have hl := NativeRustcProverX64.Transcript.load_word h1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at htag
      exact htag (by rw [show env.load (own 0) 0 8 = _ from hl]; rfl)
  have hfs1 := cut_untag rfl hfx hfs hm htag0
  have e : ({ sp with ground := none } : Sponge) = sp := by
    obtain ⟨st0, pd, gr⟩ := sp
    cases hg
    rfl
  rw [e] at hfs1
  have hsm : sampled sp = (challengeOf (duplexed sp).state, duplexed sp) := by
    obtain ⟨st0, pd, gr⟩ := sp
    cases hg
    rfl
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = (BIN.P 5).pdC.regions g from rfl, hAs.region g (by decide)]; rfl
  refine (duplex_call (A := (BIN.P 5).pdC) (B := BIN.chl) hpre hS hSd hD hAs cut2_std rfl rfl rfl cut3_task rfl rfl
    (by decide) cut3_task (by decide) rfl (List.drop_eq_nil_of_le (Nat.le_of_eq rfl))
    (o := 672) (by decide) rfl (by decide) (L := BinL a)
    (L' := fun g => BinL a g ∧ XLanes (challengeOf (duplexed sp).state) 178 g) hA hm hpc hcall hw0
    hrsp hrdi hrsi hfs1 (fun d2 j hj => gC_chl_keep (by
      rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
      · decide
      · decide
      · fin_cases t <;> decide
      · omega
      · interval_cases j <;> decide)) fun d2 hl hes => ⟨BinL.congr (fun j _ hj => gC_chl_keep (by omega)) hl, fun j => ?_⟩).mono
    fun st2 h => h.mapP fun ⟨hb, hpr2, hl, hx⟩ => ⟨hb, by
      unfold PChl
      rw [hsm]
      exact ⟨{ hpr2 with rest := by have h := hpr.rest.sample; rw [hsm] at h; exact h }, hl, hx⟩⟩
  rw [gC_chl, Env.base_eq h8, BitVec.ofNat_add, ← BitVec.add_assoc,
    word_of_usizeAt (LayoutTables.esAt_limb hes j), LayoutTables.ofNat_toNat]

end

end

end ProverAsm.Bus.X64.Products.R
