module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState
public import ProverAsm.Runtime.X64.ClaimConf
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy

/-!
# The calls of `memcpy` and `memset` in the closure's body (x86-64)

`Body`: what the body's steps take as given. `Body.memset`, `Body.memcpy`: a call on ranges of the frame, from the directive of the call to the one after it.
`Fw l d`: the frame's words `l`; `Fw.keep`: a change that misses them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf MemsetR MemcpyR)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (walk_dfR)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)

@[expose] public section

/-- **What the body's steps take as given**: where the code and the constants are, that the claim's steps `C` run it, and the two functions it calls. -/
structure Body [Host] (L : Lay) (S' : Nat) (C : Conf) (k : Nat) (d0 : DataMem) : Prop where
  geo : Geo L S' C
  cs : ConstsIn L S' C d0
  code : Placed code k
  set : MemsetR C S'
  cpy : MemcpyR C S'
  got : ∀ f ∈ ["memset", "memcpy"], Rg L S' C d0 (gotAddr f) 8 ∧ WordAt d0 (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat

/-- At a call through the GOT slot `g` of `f`: the word that takes the return address, and the slot. -/
def gotS (g f : Label) : SState :=
  (initRo [1] [8, 8] [(.rsp, .ptr 0 8)] [] [] [(.label g, 1, 0)]).withKnownBytes 1 0 8 (.label f)

/-- At a direct call: the word that takes the return address. -/
def callS : SState := initRo [] [8] [(.rsp, .ptr 0 8)] [] [] []

/-- **The body at directive `i`**: RSP the frame's base, the direction flag clear. -/
structure At [Host] (L : Lay) (S' k : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = L.F
  df : st.data.df = false
  live : Live L S' d0 st.data.dmem

/-- The frame's words `l`. -/
def Fw (L : Lay) (l : List (Nat × BitVec 64)) (d : DataMem) : Prop := ∀ p ∈ l, L.w d 0 p.1 = p.2

/-- The offsets of `l` are in the frame, outside the ranges `fl`. -/
def avoids (fl : List (Nat × Nat)) (l : List Nat) : Bool := l.all fun o ↦ decide (o + 8 ≤ frB) && fl.all fun p ↦ decide (p.2 ≤ o) || decide (o + 8 ≤ p.1)

/-- Ranges of the frame, as ranges of places. -/
def frl (fl : List (Nat × Nat)) : List (Nat × Nat × Nat) := fl.map fun p ↦ (0, p.1, p.2)

end

set_option Elab.async false

sym_walk wCpy := run code jumps [] 262 (gotS "memcpy@GOTPCREL" "memcpy")
sym_walk wSet1 := run code jumps [] 545 (gotS "memset@GOTPCREL" "memset")
sym_walk wSet2 := run code jumps [] 1332 (gotS "memset@GOTPCREL" "memset")

public section

/-- What is asked of a call's walk. -/
@[expose] def callOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] && allRegs.all fun r ↦ r == .rsp || S.reg r == some (.reg r)

theorem call_ok : callOk wCpy.S0 = true ∧ callOk wSet1.S0 = true ∧ callOk wSet2.S0 = true := by heavy_decide

section
variable {L : Lay} {l l' : List (Nat × BitVec 64)} {d d' : DataMem}

theorem Fw.sub (h : Fw L l d) (hs : ∀ p ∈ l', p ∈ l) : Fw L l' d := fun p hp ↦ h p (hs p hp)

theorem Fw.cons {o : Nat} {v : BitVec 64} (h : Fw L l d) (hw : L.w d 0 o = v) : Fw L ((o, v) :: l) d := fun p hp ↦ by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hw
  · exact h p hp

end

section
variable [Host] {C : Conf} {L : Lay} {S' k : Nat} {d0 : DataMem} (B : Body L S' C k d0)

/-- **The frame's words across a change** in the ranges `fl` of the frame and `ol` of the blocks. -/
theorem Geo.fw (hg : Geo L S' C) {l : List (Nat × BitVec 64)} {d d' : DataMem} (h : Fw L l d) {fl : List (Nat × Nat)} {ol : List (Nat × Nat × Nat)}
    (hc : Chg L S' (frl fl ++ ol) d d') (ha : avoids fl (l.map Prod.fst) = true) (hf : fl.all (fun p ↦ decide (p.2 ≤ frB)) = true)
    (ho : ∀ p ∈ ol, 0 < p.1 ∧ p.1 < 4 ∧ p.2.2 ≤ sz p.1) : Fw L l d' := fun p hp ↦ by
  have h1 := List.all_eq_true.1 ha p.1 (List.mem_map_of_mem hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [← h p hp]
  refine hg.w hc (by decide) h1.1 fun q hq ↦ ?_
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    have h2 := List.all_eq_true.1 h1.2 r hr
    have h3 := List.all_eq_true.1 hf r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h2 h3
    exact ⟨show 0 < 4 by decide, h3, fun _ ↦ h2⟩
  · obtain ⟨h2, h3, h4⟩ := ho q hq
    exact ⟨h3, h4, fun e ↦ by omega⟩

include B

/-- **A direct call** of `f`, up to its entry. -/
theorem Body.callD {f : Label} {j : Nat} {S : SState} (hw : run ProverPartClosure1.code jumps [] j callS = some [⟨[], S, .call f (j + 1)⟩]) (hS : callOk S = true)
    {st : MachineState} (h : At L S' k d0 j st) {P : MachineState → Prop}
    (cont : ∀ st1, st1.pc = Kraken.label! f → retOf st1.data = Host.addrOf (k + (j + 1)) → rspOf st1.data = L.F - 8#64 → (∀ r, r ≠ .rsp → reg st1.data r = reg st.data r) →
      st1.data.df = false → Live L S' d0 st1.data.dmem → Chg L S' [] st.data.dmem st1.data.dmem → Eventually C.tr P st1) : Eventually C.tr P st := by
  have hg := B.geo
  have hlo := hg.lo
  have htop := hg.top
  have e8 : (L.F - 8#64).toNat = L.F.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]
    rfl
  let env : Env := { Env.ofMachine st.data [(L.F - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + (j + 1))).toBitVec with roRegions := [] }
  have hlow : ∀ i < 8, L.Low S' (L.F - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold Lay.Low
    rw [w_toNat (n := 8) (by omega) hi, e8]
    omega
  have hregs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, env.regions[r]? = some (b, n) → r = 0 ∧ b = L.F - 8#64 ∧ n = 8 := by
    intro r b n hb
    rcases r with _ | r
    · cases hb; exact ⟨rfl, rfl, rfl⟩
    · cases hb
  have hwf : env.WFRo := by
    refine ⟨fun r b n hb ↦ ?_, fun r b n hb ↦ ?_, fun r r' b b' n n' hro hne hb hb' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := hregs hb
      show _ + 8 ≤ _; omega
    · obtain ⟨-, rfl, rfl⟩ := hregs hb
      exact fun i hi ↦ h.live.map _ (.inl (hlow i hi))
    · exact absurd ((hregs hb).1.trans (hregs hb').1.symm) hne
  have hin : EnvIn C.Rd C.Wr env := fun r b n hb i hi ↦ by
    obtain ⟨-, rfl, rfl⟩ := hregs hb
    exact ⟨(hg.acc _ (.inl (hlow i hi))).1, fun _ ↦ (hg.acc _ (.inl (hlow i hi))).2⟩
  have hm : Match env callS st.data := match_ofMachine_ro (m := st.data) (regions := [(L.F - 8#64, 8)]) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + (j + 1))).toBitVec)
      (ro := []) (sregions := [8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st.data = L.F - 8#64 + 8#64; rw [h.rsp, BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  simp only [callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hS
  obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hS
  refine eventually_trans _ _ _ _ (walk_dfR B.code C.lift hw hwf hin (fun lf hlf ↦ ?_) h.pc hm) fun st1 ⟨lf, hlf, ⟨hm1, _, hs1⟩, hd1⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    rfl
  obtain rfl := List.mem_singleton.1 hlf
  have hchg : Chg L S' [] st.data.dmem st1.data.dmem := fun q hq _ ↦ hm1.sameOutside_within hwf hS2 q fun ⟨p, hp, b, n, hb, h1, h2⟩ ↦ hq (by
    obtain rfl := List.mem_singleton.1 hp
    obtain ⟨-, rfl, -⟩ := hregs hb
    unfold Lay.Low
    dsimp only at h1 h2
    omega)
  refine cont st1 hs1.1 hs1.2 ?_ (fun r hr' ↦ ?_) (hd1.trans h.df) (h.live.step (hm1.kept_ro hwf) hchg fun _ h ↦ by cases h) hchg
  · refine (hm1.regs .rsp _ hS1).trans ?_
    show L.F - 8#64 + 0#64 = _
    rw [BitVec.add_zero]
  · exact hm1.regs r _ ((hS3 r (mem_allRegs r)).resolve_left fun e ↦ hr' (Reg64.eq_of_beq e))

/-- **A call through the GOT**, up to the function's entry. -/
theorem Body.call {f : Label} (hf : f ∈ ["memset", "memcpy"]) {g : Label} (hgl : (Kraken.Labels.label! g).toBitVec = gotAddr f) {j : Nat} {S : SState}
    (hw : run ProverPartClosure1.code jumps [] j (gotS g f) = some [⟨[], S, .call f (j + 1)⟩]) (hS : callOk S = true) {st : MachineState} (h : At L S' k d0 j st)
    {P : MachineState → Prop} (cont : ∀ st1, Stop.Ok (Env.ofMachine st.data []) k st1 (.call f (j + 1)) → rspOf st1.data = L.F - 8#64 →
      (∀ r, r ≠ .rsp → reg st1.data r = reg st.data r) → st1.data.df = false → Live L S' d0 st1.data.dmem → Chg L S' [] st.data.dmem st1.data.dmem →
      Eventually C.tr P st1) : Eventually C.tr P st := by
  have hg := B.geo
  have hlo := hg.lo
  have htop := hg.top
  obtain ⟨hr, hgw⟩ := B.got f hf
  have e8 : (L.F - 8#64).toNat = L.F.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]
    rfl
  let env : Env := { Env.ofMachine st.data [(L.F - 8#64, 8), (gotAddr f, 8)] (fun _ ↦ 0) (Host.addrOf (k + (j + 1))).toBitVec with roRegions := [1] }
  have hlow : ∀ i < 8, L.Low S' (L.F - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold Lay.Low
    rw [w_toNat (n := 8) (by omega) hi, e8]
    omega
  have hregs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, env.regions[r]? = some (b, n) → (r = 0 ∧ b = L.F - 8#64 ∧ n = 8) ∨ (r = 1 ∧ b = gotAddr f ∧ n = 8) := by
    intro r b n hb
    rcases r with _ | _ | r
    · cases hb; exact .inl ⟨rfl, rfl, rfl⟩
    · cases hb; exact .inr ⟨rfl, rfl, rfl⟩
    · cases hb
  have hwf : env.WFRo := by
    refine ⟨fun r b n hb ↦ ?_, fun r b n hb ↦ ?_, fun r r' b b' n n' hro hne hb hb' ↦ ?_⟩
    · rcases hregs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · show _ + 8 ≤ _; omega
      · exact hr.nw
    · rcases hregs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact fun i hi ↦ h.live.map _ (.inl (hlow i hi))
      · exact fun i hi ↦ by show (st.data.dmem.get? _).isSome; rw [hr.fix h.live hi]; exact (hr.rd i hi).2.2
    · rcases hregs hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
      · rcases hregs hb' with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩
        · exact absurd rfl hne
        · refine FoldGroup.apart_of_outside (by decide) (by decide) (by omega) fun i hi hin ↦ (hr.rd i hi).2.1 (.inl ?_)
          unfold Lay.Low
          omega
      · exact absurd (by decide : 1 ∈ [1]) hro
  have hin : EnvIn C.Rd C.Wr env := fun r b n hb i hi ↦ by
    rcases hregs hb with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨(hg.acc _ (.inl (hlow i hi))).1, fun _ ↦ (hg.acc _ (.inl (hlow i hi))).2⟩
    · exact ⟨(hr.rd i hi).1, fun hro ↦ absurd (by decide : 1 ∈ [1]) hro⟩
  have hm : Match env (gotS g f) st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(L.F - 8#64, 8), (gotAddr f, 8)]) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + (j + 1))).toBitVec)
      (ro := [1]) (sregions := [8, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [(.label g, 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = L.F - 8#64 + 8#64; rw [h.rsp, BitVec.sub_add_cancel], trivial⟩ trivial trivial
      ⟨by show (Kraken.Labels.label! g).toBitVec = gotAddr f + 0#64; rw [hgl, BitVec.add_zero], trivial⟩
    refine h0.withKnownBytes ?_
    have hw' : WordAt st.data.dmem (gotAddr f) 8 (Kraken.label! f).toBitVec.toNat := hgw.of_agree fun i hi ↦ hr.fix h.live hi
    intro i hi
    show st.data.dmem.get? (gotAddr f + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    have e := ProverAsm.Runtime.WordAt.get? hw' hi
    rwa [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]] at e
  simp only [callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hS
  obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hS
  refine eventually_trans _ _ _ _ (walk_dfR B.code C.lift hw hwf hin (fun lf hlf ↦ ?_) h.pc hm) fun st1 ⟨lf, hlf, ⟨hm1, _, hs1⟩, hd1⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    rfl
  obtain rfl := List.mem_singleton.1 hlf
  have hchg : Chg L S' [] st.data.dmem st1.data.dmem := fun q hq _ ↦ hm1.sameOutside_within hwf hS2 q fun ⟨p, hp, b, n, hb, h1, h2⟩ ↦ hq (by
    obtain rfl := List.mem_singleton.1 hp
    rcases hregs hb with ⟨-, rfl, -⟩ | ⟨h0, -, -⟩
    · unfold Lay.Low
      dsimp only at h1 h2
      omega
    · cases h0)
  refine cont st1 hs1 ?_ (fun r hr' ↦ ?_) (hd1.trans h.df) (h.live.step (hm1.kept_ro hwf) hchg fun _ h ↦ by cases h) hchg
  · refine (hm1.regs .rsp _ hS1).trans ?_
    show L.F - 8#64 + 0#64 = _
    rw [BitVec.add_zero]
  · exact hm1.regs r _ ((hS3 r (mem_allRegs r)).resolve_left fun e ↦ hr' (Reg64.eq_of_beq e))

/-- The callee's stack, from the state at its entry. -/
theorem Body.callee {st : MachineState} (hrsp : rspOf st.data = L.F - 8#64) (hdf : st.data.df = false) (hl : Live L S' d0 st.data.dmem) :
    StackOk st.data S' ∧ CallRule st.data ∧ (∀ q, scratchRet st.data S' q → L.Low S' q) ∧ ∀ q, scratch st.data S' q → L.Low S' q := by
  have hg := B.geo
  have hlo := hg.lo
  have htop := hg.top
  have hal := hg.al
  have e8 : (rspOf st.data).toNat = L.F.toNat - 8 := by
    rw [hrsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]
    rfl
  have h1 : ∀ q, scratchRet st.data S' q → L.Low S' q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)] at hq
    unfold Lay.Low
    omega
  refine ⟨⟨by omega, by omega, fun i hi ↦ hl.map _ (.inl (h1 _ (inRange_ofNat hi (by omega))))⟩, .of (by omega) hdf, h1, fun q hq ↦ ?_⟩
  rw [KeccakGkr.scratch_iff (by omega)] at hq
  unfold Lay.Low
  omega

/-- **A call of `memset`** that clears `n` bytes at `o` of the frame. -/
theorem Body.memset {j : Nat} {S : SState} (hw : run ProverPartClosure1.code jumps [] j (gotS "memset@GOTPCREL" "memset") = some [⟨[], S, .call "memset" (j + 1)⟩])
    (hS : callOk S = true) {st : MachineState} (h : At L S' k d0 j st) {o n : Nat} (hdi : reg st.data .rdi = L.F + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = 0#64) (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (hn : 0 < n) (hon : o + n ≤ frB) {P : MachineState → Prop}
    (cont : ∀ st1, At L S' k d0 (j + 1) st1 → (∀ r, calleeSaved r = true → reg st1.data r = reg st.data r) →
      Chg L S' [(0, o, o + n)] st.data.dmem st1.data.dmem → (∀ i, o ≤ i → i + 8 ≤ o + n → L.w st1.data.dmem 0 i = 0#64) → Eventually C.tr P st1) :
    Eventually C.tr P st := by
  have hg := B.geo
  have hlo := hg.lo
  have htop := hg.top
  refine B.call (f := "memset") (by decide) rfl hw hS h fun st1 hpc1 hrsp1 hregs1 hdf1 hl1 hc1 ↦ ?_
  obtain ⟨hst, hcr, hlow, hlow'⟩ := B.callee hrsp1 hdf1 hl1
  have e1 : reg st1.data .rdi = L.F + BitVec.ofNat 64 o := (hregs1 _ (by decide)).trans hdi
  have e2 : reg st1.data .rsi = 0#64 := (hregs1 _ (by decide)).trans hsi
  have e3 : (reg st1.data .rdx).toNat = n := by
    rw [hregs1 _ (by decide), hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold frB at hon; omega)
  have ea : (L.F + BitVec.ofNat 64 o).toNat = L.F.toNat + o := hg.addr (i := 0) (by decide) (show o < frB by omega)
  have ein : ∀ q, InRange (L.F + BitVec.ofNat 64 o) n q ↔ L.In 0 o (o + n) q := fun q ↦ by
    rw [Sym.inRange_iff (by rw [ea]; omega), ea]
    unfold Lay.In
    show _ ↔ L.F.toNat + o ≤ _ ∧ _ < L.F.toNat + (o + n)
    omega
  have hloc : ∀ q, L.In 0 o (o + n) q → L.Loc S' q := fun q hq ↦ .inr ⟨0, by decide, by
    unfold Lay.In at hq ⊢
    show _ ∧ _ < _ + frB
    omega⟩
  have hbyte : ∀ i < n, L.In 0 o (o + n) (L.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ (ein _).1 (inRange_ofNat hi (by omega))
  have hoff : ∀ q, L.In 0 o (o + n) q → ¬ L.Low S' q := fun q hq hq' ↦ by
    unfold Lay.In at hq
    unfold Lay.Low at hq'
    change L.F.toNat + o ≤ _ ∧ _ at hq
    omega
  refine call_leafR hpc1 B.set ⟨⟨?_, ?_, ?_, ?_⟩, hst, hcr, fun q hq ↦ (hg.acc _ (.inl (hlow q hq))).1, fun q hq ↦ ?_⟩
    fun st2 hpc2 hrsp2 ⟨⟨⟨d, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ ↦ ?_
  · exact ⟨Nat.zero_le _, hst.2.1, fun i hi ↦ by
      have := hst.2.2 (S' + i) (by omega)
      rwa [show rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' + i) = rspOf st1.data - BitVec.ofNat 64 0 + BitVec.ofNat 64 i by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]; simp] at this⟩
  · rw [e1, e3]
    exact fun i hi ↦ hl1.map _ (hloc _ (hbyte i hi))
  · rw [e1, e3]
    show _ + n ≤ _
    rw [ea]; omega
  · rw [e1, e3]
    show _ ∨ _
    rw [ea, hrsp1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]
    right
    show _ - 8 + 8 ≤ _
    omega
  · rcases hq with hq | hq
    · rw [e1, e3] at hq
      exact (hg.acc _ (hloc q ((ein q).1 hq))).2
    · exact (hg.acc _ (.inl (hlow q hq))).2
  rw [e1, e3, e2] at hbytes
  rw [e1, e3] at hso
  have hchg : Chg L S' [(0, o, o + n)] st1.data.dmem st2.data.dmem := fun q hq hq' ↦
    (hsc q fun h ↦ hq (hlow' q h)).trans (hso q fun h ↦ hq' _ (List.mem_singleton_self _) ((ein q).1 h))
  have hchg' : Chg L S' [(0, o, o + n)] st.data.dmem st2.data.dmem := hc1.trans hchg
  refine cont st2 ⟨hpc2, ?_, hdf2, hl1.step hkept hchg fun p hp ↦ ?_⟩ (fun r hr ↦ ?_) hchg' fun i hi1 hi2 ↦ ?_
  · rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  · obtain rfl := List.mem_singleton.1 hp
    exact ⟨show 0 < 4 by decide, hon⟩
  · exact (hsaved.1 r hr).trans (hregs1 r fun e ↦ by rw [e] at hr; cases hr)
  · unfold Lay.w wordAt wordOf
    have : ∀ u < 8, st2.data.dmem.get? (L.a 0 + BitVec.ofNat 64 i + BitVec.ofNat 64 u) = some 0 := fun u hu ↦ by
      have hb := hbytes (i - o + u) (by rw [List.length_replicate]; omega)
      rw [List.getElem_replicate, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o + u) = i + u by omega] at hb
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hsc _ fun h ↦ hoff _ ?_ (hlow' _ h)).trans hb
      unfold Lay.In
      rw [hg.addr (i := 0) (by decide) (show i + u < frB by omega)]
      omega
    rw [show (List.range 8).map (fun u ↦ ((st2.data.dmem.get? (L.a 0 + BitVec.ofNat 64 i + BitVec.ofNat 64 u)).getD 0).toNat * 256 ^ u) = (List.range 8).map fun _ ↦ 0 from
      List.map_congr_left fun u hu ↦ by rw [this u (List.mem_range.1 hu)]; simp]
    rfl

/-- **The call of `memcpy`** at directive `262`: `n` bytes of the frame from `b` to `a`. -/
theorem Body.memcpy {st : MachineState} (h : At L S' k d0 262 st) {a b n : Nat} (hdi : reg st.data .rdi = L.F + BitVec.ofNat 64 a)
    (hsi : reg st.data .rsi = L.F + BitVec.ofNat 64 b) (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (hn : 0 < n) (hab : a + n ≤ b) (hbn : b + n ≤ frB)
    {P : MachineState → Prop} (cont : ∀ st1, At L S' k d0 263 st1 → (∀ r, calleeSaved r = true → reg st1.data r = reg st.data r) →
      Chg L S' [(0, a, a + n)] st.data.dmem st1.data.dmem → (∀ i, i + 8 ≤ n → L.w st1.data.dmem 0 (a + i) = L.w st.data.dmem 0 (b + i)) → Eventually C.tr P st1) :
    Eventually C.tr P st := by
  have hg := B.geo
  have hlo := hg.lo
  have htop := hg.top
  refine B.call (f := "memcpy") (by decide) rfl wCpy call_ok.1 h fun st1 hpc1 hrsp1 hregs1 hdf1 hl1 hc1 ↦ ?_
  obtain ⟨hst, hcr, hlow, hlow'⟩ := B.callee hrsp1 hdf1 hl1
  have e1 : reg st1.data .rdi = L.F + BitVec.ofNat 64 a := (hregs1 _ (by decide)).trans hdi
  have e2 : reg st1.data .rsi = L.F + BitVec.ofNat 64 b := (hregs1 _ (by decide)).trans hsi
  have e3 : (reg st1.data .rdx).toNat = n := by
    rw [hregs1 _ (by decide), hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold frB at hbn; omega)
  have ea : ∀ o < frB, (L.F + BitVec.ofNat 64 o).toNat = L.F.toNat + o := fun o ho ↦ hg.addr (i := 0) (by decide) ho
  have ein : ∀ o, o + n ≤ frB → ∀ q, InRange (L.F + BitVec.ofNat 64 o) n q ↔ L.In 0 o (o + n) q := fun o ho q ↦ by
    rw [Sym.inRange_iff (by rw [ea o (by omega)]; omega), ea o (by omega)]
    unfold Lay.In
    show _ ↔ L.F.toNat + o ≤ _ ∧ _ < L.F.toNat + (o + n)
    omega
  have hloc : ∀ o, o + n ≤ frB → ∀ q, L.In 0 o (o + n) q → L.Loc S' q := fun o ho q hq ↦ .inr ⟨0, by decide, by
    unfold Lay.In at hq ⊢
    show _ ∧ _ < _ + frB
    omega⟩
  have hbyte : ∀ o, o + n ≤ frB → ∀ i < n, L.In 0 o (o + n) (L.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ (ein o ho _).1 (inRange_ofNat hi (by omega))
  have hoff : ∀ o q, L.In 0 o (o + n) q → ¬ L.Low S' q := fun o q hq hq' ↦ by
    unfold Lay.In at hq
    unfold Lay.Low at hq'
    change L.F.toNat + o ≤ _ ∧ _ at hq
    omega
  have han : a + n ≤ frB := by omega
  refine call_leafR hpc1 B.cpy ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, hcr, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    fun st2 hpc2 hrsp2 ⟨⟨⟨d, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ ↦ ?_
  · exact ⟨Nat.zero_le _, hst.2.1, fun i hi ↦ by
      have := hst.2.2 (S' + i) (by omega)
      rwa [show rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' + i) = rspOf st1.data - BitVec.ofNat 64 0 + BitVec.ofNat 64 i by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]; simp] at this⟩
  · rw [e1, e3]
    exact fun i hi ↦ hl1.map _ (hloc a han _ (hbyte a han i hi))
  · rw [e2, e3]
    exact fun i hi ↦ hl1.map _ (hloc b hbn _ (hbyte b hbn i hi))
  · rw [e1, e3]
    show _ + n ≤ _
    rw [ea a (by omega)]; omega
  · rw [e2, e3]
    show _ + n ≤ _
    rw [ea b (by omega)]; omega
  · rw [e1, e2, e3]
    show _ ∨ _
    rw [ea a (by omega), ea b (by omega)]
    omega
  · rw [e1, e3]
    show _ ∨ _
    rw [ea a (by omega), hrsp1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]
    right
    show _ - 8 + 8 ≤ _
    omega
  · rcases hq with hq | hq
    · rw [e2, e3] at hq
      exact (hg.acc _ (hloc b hbn q ((ein b hbn q).1 hq))).1
    · exact (hg.acc _ (.inl (hlow q hq))).1
  · rcases hq with hq | hq
    · rw [e1, e3] at hq
      exact (hg.acc _ (hloc a han q ((ein a han q).1 hq))).2
    · exact (hg.acc _ (.inl (hlow q hq))).2
  rw [e1, e3, e2] at hbytes
  rw [e1, e3] at hso
  have hchg : Chg L S' [(0, a, a + n)] st1.data.dmem st2.data.dmem := fun q hq hq' ↦
    (hsc q fun h ↦ hq (hlow' q h)).trans (hso q fun h ↦ hq' _ (List.mem_singleton_self _) ((ein a han q).1 h))
  have hchg' : Chg L S' [(0, a, a + n)] st.data.dmem st2.data.dmem := hc1.trans hchg
  refine cont st2 ⟨hpc2, ?_, hdf2, hl1.step hkept hchg fun p hp ↦ ?_⟩ (fun r hr ↦ ?_) hchg' fun i hi ↦ ?_
  · rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  · obtain rfl := List.mem_singleton.1 hp
    exact ⟨show 0 < 4 by decide, han⟩
  · exact (hsaved.1 r hr).trans (hregs1 r fun e ↦ by rw [e] at hr; cases hr)
  · rw [← hg.w hc1 (i := 0) (o := b + i) (by decide) (show b + i + 8 ≤ frB by omega) fun p hp ↦ by cases hp]
    unfold Lay.w wordAt wordOf
    refine congrArg (fun l : List Nat ↦ BitVec.ofNat 64 l.sum) (List.map_congr_left fun u hu ↦ ?_)
    have hu := List.mem_range.1 hu
    have hb := hbytes (i + u) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, BitVec.add_assoc, ← BitVec.ofNat_add] at hb
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc]
    have hs := hsc (L.F + BitVec.ofNat 64 (a + (i + u))) fun h ↦ hoff a _ (by
      unfold Lay.In
      rw [show (L.F + BitVec.ofNat 64 (a + (i + u))).toNat = _ from ea (a + (i + u)) (by omega)]
      show L.F.toNat + a ≤ L.F.toNat + _ ∧ L.F.toNat + _ < L.F.toNat + _
      omega) (hlow' _ h)
    rw [show st2.data.dmem.get? (L.a 0 + BitVec.ofNat 64 (a + (i + u))) = _ from hs.trans hb]
    rfl

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
