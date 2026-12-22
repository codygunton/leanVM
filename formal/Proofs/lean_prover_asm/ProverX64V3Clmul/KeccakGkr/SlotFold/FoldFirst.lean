module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldNext
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: the first entry

- `edgeEntry`: from the entry, the iterator built at `48`, the first `next`, to `f1C`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre NextPost NextSpec
  nextTable)

set_option Elab.async false

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 d : MachineData}

omit [Kraken.Labels] in
/-- The table's end, as the entry walk computes it from its length. -/
theorem lastS_val (L : Nat) (hL : 24 * L < 2 ^ 64) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 L)
      (BitVec.ofNat 64 7)) (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 L)
        (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 10) =
      BitVec.ofNat 64 (3072 * (L / 128)) := by
  have c7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have c10 : shiftCount .W64 (BitVec.ofNat 64 10) = 10 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, c7, c10, Width.bits]
  apply BitVec.eq_of_toNat_eq
  have hL' : L < 2 ^ 64 := by omega
  have hs : ((BitVec.ofNat 64 L).ushiftRight 7).toNat = L / 128 := by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL',
      Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, hs]
  have h2 : L / 128 * 2 % 2 ^ 64 = L / 128 * 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : (L / 128 + L / 128 * 2) % 2 ^ 64 = L / 128 + L / 128 * 2 := Nat.mod_eq_of_lt (by omega)
  rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl, h2, h3]
  omega

omit [Kraken.Labels] in
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- A word a walk wrote at offset `o` of the frame. -/
theorem frame_word {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hr : env.regions[0]? = some (Fb m0, 408)) {o : Nat} (ho : o + 8 ≤ 408) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + i) S'.mem = some (v, i)) :
    WordAt d'.dmem (Fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hr ho hw)

/-- A memory result's ghost after a call: the word there. -/
theorem gC_word {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {env : Env} {d2 : MachineData} (hr : env.base 0 = Fb m0) {j o : Nat}
    (hres : res.find? (fun q ↦ q.2 == j) = none)
    (hj : resM.find? (fun q ↦ q.2.2 == j) = some (0, o, j)) {v : Nat}
    (hv : WordAt d2.dmem (Fb m0 + BitVec.ofNat 64 o) 8 v) :
    gC σ' res resM env d2 j = BitVec.ofNat 64 v := by
  unfold gC
  rw [hres, hj]
  simp only
  rw [hr]
  exact ProverAsm.Runtime.word_of_wordAt hv

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData}

/-- **From the entry**: the iterator built at `48`, the first `next`, then `f1C`. -/
theorem edgeEntry (hpre : FoldPre rt S σ T cp tab c m0)
    (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k) (hnext : NextSpec) :
    Eventually (step1 Host.exe) (fun st ↦
      ∃ g, At2 k m0 400 (Out S σ m0) (HB σ m0) f1C (PF rt S σ m0 T cp tab c) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := at_entry (k := k) hpre
  have hn := hpre.nums
  have hS := hpre.hS
  have hP : 1 ≤ tab.length / 128 := by have := hpre.pairs; omega
  obtain ⟨hlab, hdf0⟩ := hA.p
  let E := entryC.envAt k (g0 m0) m0
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := by
    have := regions_base (A := entryC.toCut) (l := []) rfl hA.fixed hlab
    simpa using (show E.regions = entryC.toCut.regions (g0 m0) from rfl).trans this
  have hr0 : E.regions[0]? = some (Fb m0, 408) := by rw [hreg]; rfl
  have hb0 : E.base 0 = Fb m0 := Env.base_eq hr0
  have hv : E.vars = g0 m0 := rfl
  refine At2.walk hp hA wEntry ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hcall, hres, hrdi, hrsi, hrsp, hw, hmem⟩ := ok_entry
  -- The call's registers.
  have hrsp1 : rspOf st1.data = Fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = Fb m0 + BitVec.ofNat 64 168 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show E.base 0 + BitVec.ofInt 64 168 = _
    rw [hb0]; rfl
  have hrsi1 : reg st1.data .rsi = Fb m0 + BitVec.ofNat 64 48 := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show E.base 0 + BitVec.ofInt 64 48 = _
    rw [hb0]; rfl
  -- The run to the call.
  have hrun0 : Run rt S σ m0 [] m0 := ⟨σ, Frame.refl hpre.rt, fun _ h ↦ by cases h⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrun1 : Run rt S σ m0 [] st1.data :=
    Run.step hpre hrun0 (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p hp ↦
      .inl (.inl (inLim0_scratch hn hreg (by simp [lim0]) hp))
  -- The iterator after none.
  have hwr : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (v, i)) →
      o + 8 ≤ 408 → WordAt st1.data.dmem (Fb m0 + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ frame_word hm hr0 ho hf
  have hT4 : (g0 m0) 4 = T := (hA.fixed.regs .rsi).trans hpre.tabR
  have hT3 : (g0 m0) 3 = BitVec.ofNat 64 tab.length := (hA.fixed.regs .rdx).trans hpre.lenR
  have hT2 : (g0 m0) 2 = cp := (hA.fixed.regs .rcx).trans hpre.cR
  have w48 := hwr 48 (.lit 0) (by rw [hmem]; decide) (by decide)
  have w96 := hwr 96 (.lit 0) (by rw [hmem]; decide) (by decide)
  have w144 := hwr 144 (.var 4) (by rw [hmem]; decide) (by decide)
  have w152 := hwr 152 lastS (by rw [hmem]; decide) (by decide)
  have w160 := hwr 160 (.var 2) (by rw [hmem]; decide) (by decide)
  have hlen := hpre.tLt
  have hlast : lastS.eval E = pairAt T (tab.length / 128) := by
    simp only [lastS, Sym.eval, hv, hT4, hT3]
    rw [lastS_val _ (by omega)]
    rfl
  have hit : FmAt st1.data.dmem (reg st1.data .rsi) T cp (tab.length / 128) c 0 := by
    rw [hrsi1]
    refine ⟨?_, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), ?_, ?_, ?_, ?_⟩
    · simpa [Sym.eval] using w48
    · rw [add_add]; simpa [Sym.eval] using w96
    · rw [add_add]
      have := w144
      simp only [Sym.eval, hv, hT4] at this
      simpa [pairAt] using this
    · rw [add_add]
      have := w152
      rw [hlast] at this
      exact this
    · rw [add_add]
      have := w160
      simp only [Sym.eval, hv, hT2] at this
      exact this
  have hPc : NextPre T cp tab c 0 st1.data :=
    nextPre_of hpre hrun1 hrsp1 hrdi1 hrsi1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (Nat.zero_le _) hit
  -- `next`'s contract, then `f1C`.
  refine Eventually.mono (At2.call hA hm hpc (hnext T cp tab c 0) hPc rfl hcall
    (Rc := scratch st1.data 8) fun st2 hq ↦ ?_) fun _ h ↦ ⟨_, h⟩
  obtain ⟨hsv, hdf2, hso2, hpost⟩ := hq
  have h0 : 0 < 64 * (tab.length / 128) := by omega
  simp only [h0, ↓reduceIte] at hpost
  obtain ⟨htag, hent, hit2⟩ := hpost
  rw [hrdi1] at htag hent
  rw [hrsi1] at hit2
  have hfr : Fresh2 m0 st2.data (Out S σ m0) f1C
      (gC [] [] res1 E st2.data) 3 := fresh2_none (Nat.le_of_eq rfl)
  have heff := nextEff hpre (B := f1C) (g' := gC [] [] res1 E st2.data) hreg hrsp1 hrdi1 hrsi1
    (by decide) (by decide) hsv hso2
  refine ⟨heff, (fun q hq ↦ by cases hq), hfr, (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    (fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hres h)
    · exact .inr (.inl h)
  -- The facts after the call.
  have gw : ∀ {j o v : Nat}, res1.find? (fun q ↦ q.2.2 == j) = some (0, o, j) →
      WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 o) 8 v →
      gC [] [] res1 E st2.data j = BitVec.ofNat 64 v :=
    fun hj hw ↦ gC_word hb0 rfl hj hw
  have ga : ∀ (o : Nat) (x : Nat), (o + x) + 8 ≤ 408 → ∀ v,
      WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 x) 8 v →
      WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 (o + x)) 8 v := fun o x _ v h ↦ by
    rwa [add_add] at h
  have e1 := hent.1
  have e2 := hent.2.1
  have e3 := hent.2.2
  have c1 := (hit2.cv (by decide)).1
  have c2 := (hit2.cv (by decide)).2.1
  have c3 := (hit2.cv (by decide)).2.2
  have hfront : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 48) 8 (pairAt T 0).toNat := by
    simpa using hit2.front
  have e1' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 176) 8
      (ProverAsm.Mle.F192.ofE (item tab c 0)).c0.toNat := by
    have := e1; rwa [add_add] at this
  have e2' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 184) 8
      (ProverAsm.Mle.F192.ofE (item tab c 0)).c1.toNat := by
    have := e2; rwa [add_add, add_add] at this
  have e3' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 192) 8
      (ProverAsm.Mle.F192.ofE (item tab c 0)).c2.toNat := by
    have := e3; rwa [add_add, add_add] at this
  have c1' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 56) 8
      (ProverAsm.Mle.F192.ofE c).c0.toNat := by
    have := c1; rwa [add_add] at this
  have c2' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 64) 8
      (ProverAsm.Mle.F192.ofE c).c1.toNat := by
    have := c2; rwa [add_add, add_add] at this
  have c3' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 72) 8
      (ProverAsm.Mle.F192.ofE c).c2.toNat := by
    have := c3; rwa [add_add, add_add] at this
  have g18 : gC [] [] res1 E st2.data 18 = g0 m0 18 := by simp [gC, res1, sv, Sym.eval, hv]
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    by rw [hdf2, hm.df]; exact hdf0,
    Run.next hpre hrun1 hrsp1 hrdi1 hrsi1 (by decide) (by decide) hsv hso2⟩
  · rw [g18]; exact hlab
  · rw [gw rfl hfront, ofNat_toNat']
  · rw [gw rfl (ga 48 32 (by decide) _ (hit2.start (by decide)))]
  · rw [gw rfl (ga 48 40 (by decide) _ (hit2.stop (by decide)))]
  · rw [gw rfl (ga 48 48 (by decide) _ hit2.back)]
  · rw [gw rfl e1', ofNat_toNat']
  · rw [gw rfl e2', ofNat_toNat']
  · rw [gw rfl e3', ofNat_toNat']
  · rw [gw rfl c1', ofNat_toNat']
  · rw [gw rfl c2', ofNat_toNat']
  · rw [gw rfl c3', ofNat_toNat']
  · rw [gw rfl (ga 48 96 (by decide) _ hit2.cur), ofNat_toNat']
  · rw [gw rfl (ga 48 104 (by decide) _ hit2.last), ofNat_toNat']
  · rw [gw rfl (ga 48 112 (by decide) _ hit2.cRef), ofNat_toNat']
  · rw [gw rfl htag]

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
