module

public import ProverAsm.Whir.Open.Target.Done
public import ProverAsm.Whir.Open.Target.More
public import ProverAsm.Whir.Open.Target.Loops
import all ProverAsm.Whir.Open.Target.More
import all ProverAsm.Whir.Open.Target.Loops
import ProverAsm.Whir.Open.Calls.Args
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Whir.X64.FoldRows.Prologue
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The other claims' part of the target (x86-64)

From directive 2051 to 2126: for each other claim, its value times its power is added to the target. The target has no name here: the stretch keeps what the later cuts read, and ends.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

open ProverAsm.Whir.X64.FoldRows (add64 mul64)

set_option Elab.async false

@[expose] public section

/-- **Where the loop over the other claims is at claim `i`.** -/
structure Su [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (d1 : DataMem) (kb : List (BitVec 64 × Nat))
    (σ' : RtState) (own : List (BitVec 64 × Nat)) (s : Sponge) (ws : List (Nat × Nat)) (pw : BitVec 64) (i : Nat) (m : MachineData) : Prop where
  bag : Bag rt S σ T pool wp tb cell sc a m0 d1 kb [] openFrame σ' own s ws m
  rdx : reg m .rdx = pw + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 16
  rbx : reg m .rbx = a.claims
  rdi : reg m .rdi = BitVec.ofNat 64 (56 * i)
  rsi : reg m .rsi = BitVec.ofNat 64 (56 * a.rest.length)
  r12 : reg m .r12 = 1#64
  r13 : reg m .r13 = 4656#64
  mm0 : TwoLanes m .mm0
  mm1 : TwoLanes m .mm1
  mm10 : TwoLanes m .mm10

end

public section

/-- Two lanes that a leaf has, whatever they are. -/
theorem lanes_any [Host] {env : Env} {S : SState} {m : MachineData} (h : Match env S m) {r : RegMm} (hv : (match S.vreg r with | some [_, _] => true | _ => false) = true) : TwoLanes m r := by
  split at hv
  next x y he => exact ⟨env, x, y, h.vregs r [x, y] he⟩
  next => exact absurd hv (by decide)

theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- An offset after a product. -/
theorem off_int (b : BitVec 64) (x y : Nat) : b + BitVec.ofNat 64 x + BitVec.ofInt 64 (y : Int) = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {kb own : List (BitVec 64 × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {wo : List Nat} {st st' : MachineState} {pw : BitVec 64} {i : Nat}

local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k
local notation "Su'" => Su rt S σ T pool wp tb cell sc a m0 d1 kb σ' own s ws pw

/-- The claims' region is mapped at the entry, and does not wrap around. -/
theorem claims_mapped (E : Env') : Mapped m0.dmem a.claims (stackClaimBytes * a.rest.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hlen, hc⟩, -⟩ := E.pre
  intro j hj
  rw [List.length_map] at hlen
  have hi : j / 56 < (a.rest.map (pointOf a.μ)).length := by rw [List.length_map]; exact Nat.div_lt_of_lt_mul hj
  obtain ⟨⟨⟨c0, h0, h1, h2, -⟩, -⟩, h3, h4⟩ := hc (j / 56) hi (by rw [hlen]; rwa [List.length_map] at hi)
  have hm : j % 56 < 56 := Nat.mod_lt _ (by decide)
  have hw : ∀ {o v t : Nat}, UsizeAt m0.dmem (off (off a.claims (stackClaimBytes * (j / 56))) o) v → t < 8 → o + t = j % 56 → (m0.dmem.get? (a.claims + BitVec.ofNat 64 j)).isSome := fun {o v t} h ht e ↦ by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).1 t ht
    rwa [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show stackClaimBytes * (j / 56) + (o + t) = j by show 56 * (j / 56) + _ = _; omega] at this
  have h0' : UsizeAt m0.dmem (off (off a.claims (stackClaimBytes * (j / 56))) 0) c0 := by rw [off_zero]; exact h0
  by_cases c1 : j % 56 < 8
  · exact hw h0' c1 (Nat.zero_add _)
  by_cases c2 : j % 56 < 16
  · exact hw h1 (t := j % 56 - 8) (by omega) (by omega)
  by_cases c3 : j % 56 < 24
  · exact hw h2 (t := j % 56 - 16) (by omega) (by omega)
  by_cases c4 : j % 56 < 32
  · exact hw h3 (t := j % 56 - 24) (by omega) (by omega)
  · have := h4 (j % 56 - 32) (by rw [NativeProver.Transcript.length_toBytes]; show _ < 24; omega)
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show stackClaimBytes * (j / 56) + (32 + (j % 56 - 32)) = j by show 56 * (j / 56) + _ = _; omega] at this
    rw [this]
    rfl

omit [Host] in
theorem claims_region : (a.claims, stackClaimBytes * a.rest.length) ∈ a.regions.tail := by
  show _ ∈ (_ :: _ :: _ :: (a.claims, stackClaimBytes * a.rest.length) :: _)
  exact .tail _ (.tail _ (.tail _ (.head _)))

/-- **One claim.** -/
theorem claim_step (E : Env') (hpwo : (pw, 24 * (a.rest.length + 1)) ∈ own) (hwo : ws.map (·.1) = wo) (hc : clearOffs [(0, 0)] wo = true) (hi : i < a.rest.length)
    (hpc : st.pc = Host.addrOf (k + 2067)) (h : Su' i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ OwnSame own st.data.dmem st'.data.dmem ∧ ((i + 1 < a.rest.length ∧ st'.pc = Host.addrOf (k + 2067) ∧ Su' (i + 1) st'.data) ∨ (st'.pc = Host.addrOf (k + 2126) ∧ Su' (i + 1) st'.data))) st := by
  have hF : openFrame = 18056 := rfl
  have hk := h.bag.hold.kept
  obtain ⟨e0, x0, y0, u0⟩ := h.mm0
  obtain ⟨e1, x1, y1, u1⟩ := h.mm1
  obtain ⟨e10, x10, y10, u10⟩ := h.mm10
  let vs : List (BitVec 64) := [a.claims + BitVec.ofNat 64 (56 * i + 32), pw + BitVec.ofNat 64 (24 * (i + 1)), BitVec.ofNat 64 (56 * i), a.claims, reg st.data .rcx, reg st.data .rax, BitVec.ofNat 64 (56 * a.rest.length), 0, 0, 0, 0, 0, 0,
    reg st.data .r14, 0, 0, 0, 0, x0.eval e0, y0.eval e0, x1.eval e1, y1.eval e1, x10.eval e10, y10.eval e10]
  have hs := arg_seen E.pre E.img hk claims_region (show 0 < 56 * a.rest.length by omega) (claims_mapped E)
  have hs0 : Seen S m0 0 st.data.dmem (a.claims, stackClaimBytes * a.rest.length) := ⟨hs.pos, hs.noWrap, hs.map, hs.stack, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have hp0 : Seen S m0 0 st.data.dmem (pw, 24 * (a.rest.length + 1)) := own_seen E.home (E.argsN (Nat.zero_le 16)) hk hpwo (Nat.le_refl _) (by omega)
  have hcp : Apart a.claims (56 * a.rest.length) pw (24 * (a.rest.length + 1)) := Fragment.apart_of_disjoint (by omega) (by omega) hs.noWrap hp0.noWrap fun q hq hq' ↦
    arg_own E.pre hk claims_region (mapped_in (claims_mapped E) hq) hq hpwo hq'
  have s1 : Seen S m0 0 st.data.dmem (a.claims + BitVec.ofNat 64 (56 * i + 32), 24) := hs0.part (o := 56 * i + 32) (k := 24) (by show _ ≤ 56 * _; omega) (by decide)
  have s2 : Seen S m0 0 st.data.dmem (pw + BitVec.ofNat 64 (24 * (i + 1)), 24) := hp0.part (o := 24 * (i + 1)) (k := 24) (by show _ ≤ 24 * _; omega) (by decide)
  have a12 : Apart (a.claims + BitVec.ofNat 64 (56 * i + 32)) 24 (pw + BitVec.ofNat 64 (24 * (i + 1))) 24 := by
    have n1 : a.claims.toNat + 56 * a.rest.length ≤ 2 ^ 64 := hs.noWrap
    have n2 : pw.toNat + 24 * (a.rest.length + 1) ≤ 2 ^ 64 := hp0.noWrap
    unfold Apart at hcp ⊢
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have z := fb_zero m0
  have hP : Places st.data.dmem (l11.regions (gh m0 vs)) := by
    show Places st.data.dmem [(fb m0, 16), (a.claims + BitVec.ofNat 64 (56 * i + 32), 24), (pw + BitVec.ofNat 64 (24 * (i + 1)), 24)]
    have r0 : Mapped st.data.dmem (fb m0) 16 ∧ NoWrap (fb m0) 16 := by rw [z]; exact fr_region E hk (by decide)
    have a1 : Apart (fb m0) 16 (a.claims + BitVec.ofNat 64 (56 * i + 32)) 24 := by rw [z]; exact fr_seen E (by decide) s1
    have a2 : Apart (fb m0) 16 (pw + BitVec.ofNat 64 (24 * (i + 1))) 24 := by rw [z]; exact fr_seen E (by decide) s2
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr a12⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl
      · exact r0
      · exact ⟨s1.map, s1.noWrap⟩
      · exact ⟨s2.map, s2.noWrap⟩
    · rcases hr with rfl | rfl
      · exact a1
      · exact a2
  have hdx : pw + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofInt 64 40 = pw + BitVec.ofNat 64 (24 * (i + 1 + 1)) + BitVec.ofNat 64 16 := by
    rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 24 * (i + 1) + 40 = 24 * (i + 1 + 1) + 16 by omega]
  have hdi : BinOp.apply .add .W64 (BitVec.ofNat 64 56) (BitVec.ofNat 64 (56 * i)) = BitVec.ofNat 64 (56 * (i + 1)) := by rw [add64, ← BitVec.ofNat_add, show 56 + 56 * i = 56 * (i + 1) by omega]
  have hal : BinOp.apply .add .W64 a.claims (BitVec.ofNat 64 (56 * i)) = a.claims + BitVec.ofNat 64 (56 * i + 32) + BitVec.ofInt 64 (-32) := by
    rw [add64, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]
  have leaf : ∀ (lf : Leaf) (st' : MachineState), lf.Holds (l11.envAt k (gh m0 vs) st.data) k st' → lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [] = true → lf.S.reg .rdx = some (.ptr 2 40) → lf.S.reg .rbx = some (.var 21) → lf.S.reg .rdi = some (.bin .add .W64 (.lit 56) (.var 20)) →
      lf.S.reg .rsi = some (.var 24) → lf.S.reg .r12 = some (.lit 1) → lf.S.reg .r13 = some (.lit 4656) → TwoLanes st'.data .mm0 → TwoLanes st'.data .mm1 → TwoLanes st'.data .mm10 → OwnSame own st.data.dmem st'.data.dmem ∧ Su' (i + 1) st'.data :=
    fun lf st' hl g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 ↦ by
      obtain ⟨b1, o1⟩ := h.bag.leafF (ws' := ws) (fs' := []) E hP hl rfl g1 [] 0 0 (by decide) g2 (fun p hp ↦ absurd hp List.not_mem_nil) (fun _ h ↦ h) (fun _ h ↦ h) hwo (by rw [hc]; rfl)
      exact ⟨fun b _ q _ ↦ o1 q fun ⟨p, hp, _⟩ ↦ absurd hp List.not_mem_nil, b1, (hl.1.regs _ _ g3).trans hdx, hl.1.regs _ _ g4, (hl.1.regs _ _ g5).trans hdi, hl.1.regs _ _ g6, hl.1.regs _ _ g7, hl.1.regs _ _ g8, g9, g10, g11⟩
  refine list_walk E v11 hP hpc ⟨rsp_fb h.bag, h.rdx, h.rbx, h.rdi, rfl, rfl, h.rsi, h.r12, h.r13, rfl, trivial⟩ trivial trivial ⟨hal, trivial⟩ ⟨vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u10 rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := leaf _ st' hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (lanes_any hl.1 (by decide +kernel)) (lanes_any hl.1 (by decide +kernel)) (lanes_any hl.1 (by decide +kernel))
    have hc : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (56 * a.rest.length)) (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (BitVec.ofNat 64 (56 * i)))) = true := hl.2.1.1
    rw [hdi] at hc
    refine ⟨h1, .inl ⟨?_, hl.2.2, h2⟩⟩
    have hn : ¬ i + 1 = a.rest.length := fun e ↦ of_decide_eq_true (not_eq_test hc).symm (by rw [e])
    omega
  · obtain ⟨h1, h2⟩ := leaf _ st' hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (lanes_any hl.1 (by decide +kernel)) (lanes_any hl.1 (by decide +kernel)) (lanes_any hl.1 (by decide +kernel))
    exact ⟨h1, .inr ⟨hl.2.2, h2⟩⟩

/-- **All the other claims.** -/
theorem claims_loop (E : Env') (hpwo : (pw, 24 * (a.rest.length + 1)) ∈ own) (hwo : ws.map (·.1) = wo) (hc : clearOffs [(0, 0)] wo = true) :
    ∀ n i (st : MachineState), a.rest.length - i = n → i < a.rest.length → st.pc = Host.addrOf (k + 2067) → Su' i st.data →
      Eventually (step1 Host.exe) (fun st' ↦ OwnSame own st.data.dmem st'.data.dmem ∧ st'.pc = Host.addrOf (k + 2126) ∧ ∃ j, Su' j st'.data) st
  | 0, i, st, hn, hi, _, _ => absurd hn (by omega)
  | n + 1, i, st, hn, hi, hpc, h => (claim_step E hpwo hwo hc hi hpc h).bind fun st' ⟨ho, h⟩ ↦ h.elim
      (fun ⟨g1, g2, g3⟩ ↦ (claims_loop E hpwo hwo hc n (i + 1) st' (by omega) g1 g2 g3).mono fun _ ⟨ho', h⟩ ↦ ⟨ho.trans ho', h⟩) fun ⟨g1, g2⟩ ↦ .done _ ⟨ho, g1, _, g2⟩

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {own : List (BitVec 64 × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState}
  {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {pw p q : BitVec 64} {cb ct : Nat} {sw : List E}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

/-- **From 2051 to 2126**: the other claims are in the target, or there is none. -/
theorem to_store (E : Env') (hN : NewBlock a pt ct pw p own) (hl : sw.length = 192) (b : Bag' [] openFrame σ' own s (doneW a pw p) st.data) (hc : ClaimAt a pt ct sw st.data.dmem p)
    (h12 : reg st.data .r12 = 1#64) (h13 : reg st.data .r13 = 4656#64) (hbx : reg st.data .rbx = a.claims) (h0 : TwoLanes st.data .mm0) (hpc : st.pc = Host.addrOf (k + 2051)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 2126) → Bag' [] openFrame σ' own s (doneW a pw p) st'.data → ClaimAt a pt ct sw st'.data.dmem p →
      reg st'.data .r12 = 1#64 → reg st'.data .r13 = 4656#64 → TwoLanes st'.data .mm0 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlp := own_live b.hold.kept hN.held
  have hbl : NoWrap p 4632 := by
    have h1 : p.toNat + 4656 ≤ 2 ^ 64 := hlp.2.1
    show p.toNat + 4632 ≤ 2 ^ 64
    omega
  have hpwo := b.sub _ pw_kb
  have keep : ∀ {m m' : MachineData}, OwnSame own m.dmem m'.dmem → ClaimAt a pt ct sw m.dmem p → ClaimAt a pt ct sw m'.dmem p := fun h hc ↦
    hc.copied hl hbl ((Eqs.ofOwn h (.inr ⟨_, hN.held, rfl, Nat.le_refl _⟩)).mono (show 4632 ≤ 4656 by decide))
  obtain ⟨env, x, y, hv⟩ := h0
  have hrl : (BitVec.ofNat 64 a.rest.length).toNat = a.rest.length := ofNat_wd (b.get 168 rfl)
  have T19 : GotTmpl 16 S m0 t19 "memcpy" [0, BitVec.ofNat 64 a.rest.length, x.eval env, y.eval env] [] st.data.dmem := .nil (by decide) rfl
  refine b.walk E (Nat.le_refl 16) T19 w19 hpc rfl rfl trivial ⟨fw_ok T19 b (v := a.rest.length) rfl hrl, fw_ok T19 b (v := a.rest.length) rfl hrl, trivial⟩ ⟨got_base T19, trivial⟩ rfl ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun s1 hl1 hr1 ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain ⟨b1, -, o1⟩ := b.leaf (ws' := doneW a pw p) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T19 hl1 [] (o := 8) (wo := doneO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
    exact cont s1 hl1.2.2 b1 (keep o1 hc) ((tmpl_reg hl1 (r := .r12) (v := .reg .r12) (by decide +kernel)).trans h12) ((tmpl_reg hl1 (r := .r13) (v := .reg .r13) (by decide +kernel)).trans h13)
      (lanes_any hl1.1 (by decide +kernel)) hr1
  obtain ⟨b1, -, o1⟩ := b.leaf (ws' := doneW a pw p) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T19 hl1 [] (o := 8) (wo := doneO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have hne : a.rest.length ≠ 0 := fun e ↦ by
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 a.rest.length)) (BitVec.ofNat 64 0) = false := hl1.2.1.1
    exact of_decide_eq_false ((test_zero _).symm.trans hc) (by rw [e]; rfl)
  have hro : (addrOf ".LCPI648_0", 16) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI648_0", shuffleA), List.mem_append_left _ List.mem_cons_self, rfl⟩))
  obtain ⟨g1, g2⟩ := table_seen E b1 hro (show 0 < 16 by decide)
  have hal : (addrOf ".LCPI648_0").toNat % 16 = 0 := ((Ring.tables_at E.pre).2.1 (".LCPI648_0", shuffleA) (List.mem_append_left _ List.mem_cons_self)).1.2
  obtain ⟨env', x', y', hv'⟩ : TwoLanes s1.data .mm0 := lanes_any hl1.1 (by decide +kernel)
  have T19' : GotTmpl 0 S m0 t19' "memcpy" [addrOf ".LCPI648_0", BitVec.ofNat 64 a.rest.length, pw, x'.eval env', y'.eval env'] [(addrOf ".LCPI648_0", 16)] s1.data.dmem := .one (by decide) rfl g1 (g2 _ (by decide))
  refine b1.walk E (Nat.zero_le 16) T19' w19' hl1.2.2 rfl rfl ⟨tmpl_reg hl1 (r := .rcx) (v := .var 20) (by decide +kernel), trivial⟩ ⟨fw_ok T19' b1 (v := pw.toNat) rfl rfl, fw_ok T19' b1 (v := 3) rfl rfl, trivial⟩ ⟨got_base T19', rfl, trivial⟩ rfl ⟨vec_two hv' rfl rfl, trivial⟩
    ⟨?_, trivial⟩ ⟨trivial, trivial⟩ hr1 ⟨fun s2 hl2 hr2 ↦ ?_, trivial⟩
  · show (BinOp.apply .and .W64 (addrOf ".LCPI648_0" + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ProverAsm.Whir.X64.FoldRows.and15_toNat, hal]
    decide
  obtain ⟨b2, -, o2⟩ := b1.leaf (ws' := doneW a pw p) (fs' := []) (f' := openFrame) E (Nat.zero_le 16) T19' hl2 [] (o := 8) (wo := doneO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  have hkeep : ∀ r, w19.S0.reg r = some (.reg r) → w19'.S0.reg r = some (.reg r) → reg s2.data r = reg st.data r := fun r h h' ↦ (tmpl_reg hl2 h').trans (tmpl_reg hl1 h)
  have h2 : Su rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw) σ' own s (doneW a pw p) pw 0 s2.data := {
    bag := b2
    rdx := (tmpl_reg hl2 (r := .rdx) (v := .bin .add .W64 (.var 21) (.lit 40)) (by decide +kernel)).trans (by
      show BinOp.apply .add .W64 pw (BitVec.ofNat 64 40) = _
      rw [add64, BitVec.add_assoc, ← BitVec.ofNat_add])
    rbx := (hkeep .rbx (by decide +kernel) (by decide +kernel)).trans hbx
    rdi := tmpl_reg hl2 (r := .rdi) (v := .lit 0) (by decide +kernel)
    rsi := (tmpl_reg hl2 (r := .rsi) (v := .bin .mul .W64 (.var 20) (.lit 56)) (by decide +kernel)).trans (by
      show BinOp.apply .mul .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 56) = _
      rw [mul64, ← BitVec.ofNat_mul, Nat.mul_comm])
    r12 := (hkeep .r12 (by decide +kernel) (by decide +kernel)).trans h12
    r13 := (hkeep .r13 (by decide +kernel) (by decide +kernel)).trans h13
    mm0 := lanes_any hl2.1 (by decide +kernel)
    mm1 := lanes_any hl2.1 (by decide +kernel)
    mm10 := lanes_any hl2.1 (by decide +kernel) }
  exact (eventually_reaches (claims_loop E hpwo (wo := doneO) rfl (by decide +kernel) _ 0 s2 rfl (by omega) hl2.2.2 h2)).bind fun s3 ⟨⟨o3, hpc3, j, h3⟩, hr3⟩ ↦
    cont s3 hpc3 h3.bag (keep ((o1.trans o2).trans o3) hc) h3.r12 h3.r13 h3.mm0 (hr2.trans hr3)

end

#guard_axioms to_store

end

end ProverAsm.Whir.Open.Target
