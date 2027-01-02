module

public import ProverAsm.Commit.X64.Rows.CosetFirst
public import ProverAsm.Commit.X64.Rows.PartsGrow
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the loop over the cosets

`cosets_run` goes from the head of the loop (438) to its end (484): each call of `next` gives the next coset, and its record
goes at the end of the records, whose block grows when it is full. At the end the records are those of all the cosets.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Commit.X64.RebuildNext (IsRun NextSpec)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym reserveLbl reserveLbl_eq)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- All the records are made. -/
def AtNE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L cap cs, RebI rt σ0 m0 N start deep maxG nl n ps L cap cs (subsOf ps (N - deep)).length g d

/-- After a call of `next` in the loop. -/
def AtNB (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (AtNE rt σ0 m0 N start deep maxG nl n ps g d ∧ g 49 = BitVec.ofNat 64 (2 ^ 64 - 1)) ∨
    ∃ L cap cs r q, RebP rt σ0 m0 N start deep maxG nl n ps L cap cs i r q g d ∧ 0 < cap ∧ cs.length ≤ cap ∧
      g 42 = BitVec.ofNat 64 cap ∧ g 52 = BitVec.ofNat 64 cs.length ∧ g 53 = BitVec.ofNat 64 (48 * cs.length + 40)

/-- With room for the record. -/
def AtNG (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L cap cs r q, RebP rt σ0 m0 N start deep maxG nl n ps L cap cs i r q g d ∧ cs.length < cap ∧
      g 42 = BitVec.ofNat 64 cap ∧ g 52 = BitVec.ofNat 64 cs.length ∧ g 53 = BitVec.ofNat 64 (48 * cs.length + 40)

/-- Before the store of the record. -/
def AtNP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L cap cs r q, RebP rt σ0 m0 N start deep maxG nl n ps L cap cs i r q g d ∧ cs.length < cap ∧
      g 42 = BitVec.ofNat 64 cap ∧ g 52 = BitVec.ofNat 64 cs.length ∧ g 53 = BitVec.ofNat 64 (48 * cs.length + 40) ∧
      g 33 = off (g 41) (48 * cs.length)

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {i : Nat}

sym_walk wNL := run code jtR cutsR 438 nL.S

/-- **A call of `next`.** -/
theorem nL_step (hp : Placed code k) (hnext : NextSpec rt Sn) (hSn : Sn + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hgg : deep - start < 64)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nL (AtNL rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nB
      (AtNB rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) ∨ AllocAbort st') st := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hc : Std1 nL = true := by decide +kernel
  have hstd := hW1.std7' hS hc hA
  obtain ⟨⟨L, cap, cs, hI⟩, h43, h44, h45⟩ := hA.p
  have hi := hI.cos.get.1
  have hwc := length_subsOf ps (N - deep)
  have hcl := hW1.cnt_lt
  have fx : ∀ {j : Nat} {v : BitVec 64},
      (j, v) ∈ fixR N start deep maxG nl n ps.length (subsOf ps (N - deep)).length → g j = v := fun h => hI.fix _ h
  have hb0 : (nL.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNL ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have u : ∀ {o : Nat} {v : Sym} {x : Nat}, (⟨0, o, 8, v⟩ : Write) ∈ nL.words → (∀ t < 8, findWrite 0 (o + t) wNL.S0.mem = none) →
      o + 8 ≤ 616 → v.eval (nL.envAt k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 64 →
      UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) x := fun hv hf ho he hx => by
    have := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm hv hb0 ho hf
    rwa [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  have a : ∀ {o o' : Nat}, (⟨0, o, 8, .ptr 0 o'⟩ : Write) ∈ nL.words → (∀ t < 8, findWrite 0 (o + t) wNL.S0.mem = none) →
      o + 8 ≤ 616 → UsizeAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o)
        (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o').toNat := fun hv hf ho => by
    have := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm hv hb0 ho hf
    rwa [hstd.ptr] at this
  have hdrop : ((subsOf ps (N - deep)).drop i).length = (subsOf ps (N - deep)).length - i := List.length_drop
  have egg : (Sym.bin .sub .W64 (.var 25) (.var 38)).eval (nL.envAt k g st.data) = BitVec.ofNat 64 (deep - start) :=
    sub_ev (fx (by simp [fixR, fixN])) (fx (by simp [fixR, fixN])) hW.start_le
  refine Eventually.mono (next_held hC hW1.al hSn hnext hA hc hstd (no_reg (by decide)) hI.df hI.blks hm hpc (B := nB)
    rfl rfl (oo := 376) (oi := 152) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((hm.regs .rdi (.ptr 0 376) rfl).trans (hstd.ptr 376)) ((hm.regs .rsi (.ptr 0 152) rfl).trans (hstd.ptr 152))
    (p := off (g 24) (8 * i)) (pb := g 24) (zb := 8 * ps.length) (op := 8 * i) (n0 := i) (gg := deep - start)
    (rest := (subsOf ps (N - deep)).drop i) hI.mem (by have := hW1.ps0; omega) rfl
    (by rw [hdrop]; omega) (fun j hj => ?_) hgg (by rw [hdrop]; omega)
    ⟨?_, ?_, a (by decide) (by decide +kernel) (by decide),
      a (by decide) (by decide +kernel) (by decide), a (by decide) (by decide +kernel) (by decide),
      a (by decide) (by decide +kernel) (by decide), u (v := .var 45) (by decide) (by decide +kernel) (by decide) h45
        (by omega), u (by decide) (by decide +kernel) (by decide) egg (by omega),
      u (v := .var 58) (by decide) (by decide +kernel) (by decide) (fx (by simp [fixR, fixN]))
        (Nat.pow_lt_pow_right (by decide) hgg)⟩
    (σs := [])
    (rM := [(0, 152, 43), (0, 160, 44), (0, 248, 45), (0, 376, 46), (0, 384, 47), (0, 392, 48), (0, 400, 49),
      (0, 408, 50), (0, 416, 51)]) (lim := [(0, 0, 608)])
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
    (fun _ _ j hj => ?_) (P' := AtNB rt σ0 m0 N start deep maxG nl n ps i)
    fun d2 g' hg' hdf2 hs hres => ?_) fun _ h => h
  · rw [hdrop] at hj
    rw [List.getElem_drop, off, addr_add, ← Nat.mul_add]
    exact hI.subs (i + j) (by omega)
  · have := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 0) (o := 152) (v := .var 43) (by decide) hb0 (by decide)
      (by decide +kernel)
    rwa [show (Sym.var 43).eval (nL.envAt k g st.data) = _ from h43] at this
  · rw [hdrop]
    exact u (v := .var 44) (by decide) (by decide +kernel) (by decide) h44 (by omega)
  · simp only [keep7, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hw : ∀ o, word d2.dmem ((nL.envAt k g st.data).base 0 + BitVec.ofNat 64 o) =
        word d2.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 o) := fun o => by rw [Env.base_eq hb0]
    have hk : ∀ j ∈ keepI, g' j = g j := fun j hj => by
      subst hg'
      simp only [keepI, keepR, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h24 : g' 24 = g 24 := hk 24 (by decide)
    have h41 : g' 41 = g 41 := hk 41 (by decide)
    rcases hres with ⟨h0, h49, hB2⟩ | ⟨r, q, hy, hB2⟩
    · have hiw : i = (subsOf ps (N - deep)).length := by
        have := congrArg List.length h0
        rw [hdrop] at this
        simp at this
        omega
      subst hiw
      refine .inl ⟨⟨L, cap, cs, hI.move hs hB2 hdf2 hk⟩, ?_⟩
      have e : g' 49 = word d2.dmem (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (376 + 24)) := by
        subst hg'
        exact hw 400
      rw [e]
      exact word_of_usizeAt h49
    · refine .inr ⟨_, cap, cs, r, q, { toRebC := hI.toRebC.move hs hI.mem hB2 (List.mem_cons_of_mem _ hI.mem) hdf2 ?_
                                       perm := ?_
                                       cos := hI.cos
                                       recs := ?_
                                       rows := ?_
                                       item := ?_ }, hI.cap0, hI.len, (hk 42 (by decide)).trans hI.g42,
        (hk 52 (by decide)).trans hI.g52, (hk 53 (by decide)).trans hI.g53⟩
      · exact fun j hj => hk j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hj))))
      · rw [h24, h41, List.map_append]
        exact (hI.perm.cons _).trans (List.perm_append_singleton (Coset.blk ⟨i, r, q⟩) _).symm
      · rw [h41]
        refine hI.recs.move fun t ht => hs (g 41, 48 * cap) (hI.perm.mem_iff.mpr List.mem_cons_self) _ ?_
        have := hI.len
        dsimp only
        omega
      · exact hI.rows.same hs fun c hc => hI.perm.mem_iff.mpr
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
      · subst hg'
        exact Item.of_yes hy rfl (hw 152) (hw 160) (hw 248) (hw 376) (hw 384) (hw 392) (hw 400) (hw 408) (hw 416)

omit [Host] in
/-- The record's place from the offset that the code keeps, 40 bytes past it. -/
theorem back40 {L t : Nat} {a : BitVec 64} (hL : BitVec.ofNat 64 40 + BitVec.ofNat 64 L = 0#64) :
    a + BitVec.ofNat 64 (t + 40) + BitVec.ofNat 64 L = off a t := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc (BitVec.ofNat 64 t), hL, BitVec.add_zero]

omit [Host] in
theorem ghostsKept_mono {σs : List (Nat × Sym)} {ex js js' : List Nat} (h : GhostsKept σs ex js = true)
    (hs : ∀ j ∈ js', j ∈ js) : GhostsKept σs ex js' = true :=
  List.all_eq_true.mpr fun j hj => List.all_eq_true.mp h j (hs j hj)

/-- An edge to the store of the record. -/
theorem to_nP {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {Sy : SState} {st1 : MachineState}
    (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hrs : c.rs.length ≤ 7) (hm : Match (c.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + 427))
    {L₀ : Nat} (hL : BitVec.ofNat 64 40 + BitVec.ofNat 64 L₀ = 0#64)
    (hgk : GhostsKept [(33, .bin .add .W64 (.bin .add .W64 (.var 41) (.var 53)) (.lit L₀))] []
      ([24, 43, 44, 45, 46, 47, 48, 49, 50, 51] ++ keep7 ++ keepR) = true)
    (hok : edgeOk2 [(33, .bin .add .W64 (.bin .add .W64 (.var 41) (.var 53)) (.lit L₀))] c nP 7 Sy
      [(0, 0, 608)] = true) (ht : LimB c [(0, 0, 608)] = true)
    (h : AtNG rt σ0 m0 N start deep maxG nl n ps i g st.data) :
    ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nP (AtNP rt σ0 m0 N start deep maxG nl n ps i) g st1
      (rtRel σ0.own) := by
  obtain ⟨L, cap, cs, r, q, hP, hroom, h42, h52, h53⟩ := h
  have h33 : (Sym.bin .add .W64 (.bin .add .W64 (.var 41) (.var 53)) (.lit L₀)).eval (c.envAt k g st.data) =
      off (g 41) (48 * cs.length) := by
    show g 41 + g 53 + BitVec.ofNat 64 L₀ = _
    rw [h53]
    exact back40 hL
  obtain ⟨h1, hs⟩ := hP.toRebC.leaf hW hS hA hc hrs hm (edgeOk2_within hok)
    (g' := gOf [(33, .bin .add .W64 (.bin .add .W64 (.var 41) (.var 53)) (.lit L₀))]
      (c.envAt k g st.data)) fun j hj => ghostsKept_gOf hgk (List.mem_append_right _ hj)
  have hmr : (g 41, 48 * cap) ∈ L := hP.perm.mem_iff.mpr List.mem_cons_self
  obtain ⟨σ, -, -, hnb⟩ := h1.blks
  have hnb' := (hnb _ hmr).2.2.sub (o := 48 * cs.length) (n' := 48) (by dsimp only; omega) (by decide)
  refine ⟨_, to_edge (B := nP) hA hc hm hpc hok ht (by decide +kernel) rfl rfl
    (ghostsKept_mono hgk fun _ hj =>
      List.mem_append_left _ (List.mem_append_right _ hj)) rfl (fun p hp => ?_) (fresh_new hW.toArmPre hS (σ := σ) (gr := 33) (z := 48) (by decide)
      (by decide +kernel) rfl rfl ((fix7 hA hc).kept fun j hj => ghostsKept_gOf hgk
        (List.mem_append_left _ (List.mem_append_right _ hj))) ?_)
    ⟨L, cap, cs, r, q, { toRebC := h1
                         perm := hP.perm
                         cos := hP.cos
                         recs := ?_
                         rows := ?_
                         item := hP.item.move hs (hP.perm.mem_iff.mpr ?_) fun j hj =>
                          ghostsKept_gOf hgk (List.mem_append_left _ (List.mem_append_left _ hj)) },
      hroom, h42, h52, h53, h33⟩⟩
  · obtain rfl := List.mem_singleton.mp hp
    show g 41 + g 53 = _ + BitVec.ofInt 64 40
    rw [Env.base_eq (show (nP.envAt k _ st1.data).regions[7]? = some ((Sym.bin .add .W64 (.bin .add .W64 (.var 41) (.var 53))
      (.lit L₀)).eval (c.envAt k g st.data), 48) from rfl), h33, h53, off, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  · show NewBlk σ0 m0 σ st1.data ((Sym.bin .add .W64 (.bin .add .W64 (.var 41) (.var 53))
      (.lit L₀)).eval (c.envAt k g st.data)) 48
    rw [h33]
    exact hnb'
  · refine hP.recs.move fun t ht => hs (g 41, 48 * cap) hmr _ ?_
    dsimp only
    omega
  · exact hP.rows.same hs fun c hc => hP.perm.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ hc))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Coset.blk)
      (List.mem_append_right _ (List.mem_singleton_self (⟨i, r, q⟩ : Coset)))))

sym_walk wNB := run code jtR cutsR 443 nB.S

/-- **After `next`**: the end, room for the record, or the growth of the records. -/
theorem nB_step (hp : Placed code k) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hfew : ps.length < 2 ^ 51)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nB (AtNB rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nE
        (AtNE rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) ∨
      (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nP (AtNP rt σ0 m0 N start deep maxG nl n ps i) g st'
        (rtRel σ0.own)) ∨
      (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nG (AtNG rt σ0 m0 N start deep maxG nl n ps i) g st'
        (rtRel σ0.own)) ∨ AllocAbort st') st := by
  have hS : 608 ≤ S := by omega
  have hW1 := hW.toArmPre
  have hC := hW1.ctx hS
  have hc : Std1 nB = true := by decide +kernel
  have hstd := hW1.std7' hS hc hA
  have hwc := length_subsOf ps (N - deep)
  have t49 : ∀ {x : Nat}, g 49 = BitVec.ofNat 64 x → x < 2 ^ 64 →
      (SBool.cmp .eq .W64 (.var 49) (.lit 18446744073709551615)).eval (nB.envAt k g st.data) =
        decide (x = 18446744073709551615) := fun h hx =>
    eq_ev (env := nB.envAt k g st.data) (a := .var 49) (b := .lit 18446744073709551615) h rfl hx (by decide)
  have hsome : (SBool.cmp .eq .W64 (.var 49) (.lit 18446744073709551615)).eval (nB.envAt k g st.data) = false →
      ∃ L cap cs r q, RebP rt σ0 m0 N start deep maxG nl n ps L cap cs i r q g st.data ∧ 0 < cap ∧ cs.length ≤ cap ∧
      g 42 = BitVec.ofNat 64 cap ∧ g 52 = BitVec.ofNat 64 cs.length ∧ g 53 = BitVec.ofNat 64 (48 * cs.length + 40) :=
    fun h => hA.p.resolve_left fun ⟨_, h1⟩ => by
      rw [t49 h1 (by decide)] at h
      revert h
      decide
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNB ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have hE : AtNE rt σ0 m0 N start deep maxG nl n ps g st.data := by
      rcases hA.p with h | ⟨L, cap, cs, r, q, hP, -⟩
      · exact h.1
      · have h := ht.1
        change _ = true at h
        have := run_le hP.item.run
        rw [t49 hP.item.g49 (by omega), decide_eq_true_eq] at h
        omega
    obtain ⟨L, cap, cs, hI⟩ := hE
    have hok : edgeOk2 [] nB nE 7 wNB.S0 [(0, 0, 608)] = true := by decide +kernel
    obtain ⟨h1, hs⟩ := hI.toRebC.leaf hW hS hA hc (by decide) hm (edgeOk2_within hok)
      (g' := gOf [] (nB.envAt k g st.data)) fun j hj => ghostsKept_gOf (by decide +kernel) hj
    exact .done _ (.inl ⟨_, to_edge (B := nE) hA hc hm hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) (al := []) rfl (fun p hp => by cases hp) (fresh2_none (by decide))
      ⟨L, cap, cs, hI.move hs h1.blks h1.df fun _ _ => rfl⟩⟩)
  · obtain ⟨L, cap, cs, r, q, hP, hc0, hlen, h42, h52, h53⟩ := hsome ht.2.1
    have hi := hP.cos.get
    have hcap : cap < 2 ^ 64 := by
      have := (hP.blks.choose_spec.1.1.2.1.2.2 (g 41, 48 * cap) (by
        rw [hP.blks.choose_spec.2.1]
        exact List.mem_append_left _ (hP.perm.mem_iff.mpr List.mem_cons_self))).2.2.2.1
      dsimp only at this
      omega
    have h := ht.1
    change (!_) = true at h
    rw [eq_ev (env := nB.envAt k g st.data) (a := .var 52) (b := .var 42) h52 h42 (by omega) hcap, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact .done _ (.inr (.inl (to_nP hS hW hA hc (by decide) hm hpc (L₀ := 18446744073709551576) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨L, cap, cs, r, q, hP, by omega, h42, h52, h53⟩)))
  · obtain ⟨L, cap, cs, r, q, hP, hc0, hlen, h42, h52, h53⟩ := hsome ht.2.1
    have hi := hP.cos.get
    have hcap : cap < 2 ^ 64 := by
      have := (hP.blks.choose_spec.1.1.2.1.2.2 (g 41, 48 * cap) (by
        rw [hP.blks.choose_spec.2.1]
        exact List.mem_append_left _ (hP.perm.mem_iff.mpr List.mem_cons_self))).2.2.2.1
      dsimp only at this
      omega
    have h := ht.1
    change (!_) = false at h
    rw [eq_ev (env := nB.envAt k g st.data) (a := .var 52) (b := .var 42) h52 h42 (by omega) hcap, Bool.not_eq_false',
      decide_eq_true_eq] at h
    obtain ⟨pre, post, hL⟩ := List.append_of_mem (hP.perm.mem_iff.mpr List.mem_cons_self : (g 41, 48 * cap) ∈ L)
    have hperm : (pre ++ post).Perm ((g 24, 8 * ps.length) :: (cs ++ [(⟨i, r, q⟩ : Coset)]).map Coset.blk) := by
      have := hP.perm
      rw [hL] at this
      exact (List.perm_middle.symm.trans this).cons_inv
    have hb0 : (nB.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := hstd.frame'
    have hcapN : (g 42).toNat = cap := by rw [h42, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
    have w42 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 0) (o := 112) (v := .var 42) (by decide) hb0
      (by decide) (by decide +kernel)
    have w41 := ProverAsm.Bus.X64.LayoutTables.known_usize hA hm (r := 0) (o := 120) (v := .var 41) (by decide) hb0
      (by decide) (by decide +kernel)
    rw [show (Sym.var 42).eval (nB.envAt k g st.data) = g 42 from rfl, hcapN] at w42
    have hdx : reg st1.data .rdx = (Sym.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.var 44) (.lit 1)) (.lit 1)
        (.lit 0))).eval (nB.envAt k g st.data) := hm.regs .rdx _ rfl
    refine Eventually.mono (grow_mid hC hW1.al hSr (l := reserveLbl) (size := 48) (by decide)
      (by rw [reserveLbl_eq]; exact hres) hA hc hstd (no_reg (by decide)) hP.df hc0 (p := g 41) (pre := pre) (bs := post)
      (hL ▸ hP.blks) hm hpc (B := nG) rfl rfl (o := 112) (by decide) (by decide)
      ((hm.regs .rdi (.ptr 0 112) rfl).trans (hstd.ptr 112))
      (by rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 52) rfl, ← h]; exact h52)
      (by rw [hdx]; exact grow_more)
      (by
        have h2 : (reg st1.data .rdx).toNat ≤ 2 := by rw [hdx]; exact grow_few
        omega)
      (hm.regs .rcx (.lit 8) rfl) (hm.regs .r8 (.lit 48) rfl) w42 w41
      (σs := []) (a := 42) (b := 41) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ _ j hj => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
      (P' := AtNG rt σ0 m0 N start deep maxG nl n ps i)
      fun d2 g' hg' hdf2 hs cap' hcap' ha hold hblk => ?_) fun st2 h => ?_
    · simp only [keep7, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hk : ∀ j ∈ [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] ++ keepR, g' j = g j := fun j hj => by
        subst hg'
        simp only [keepR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h24 : g' 24 = g 24 := hk 24 (by decide)
      have hm24 : (g 24, 8 * ps.length) ∈ pre ++ post := hperm.mem_iff.mpr List.mem_cons_self
      refine ⟨_, cap', cs, r, q, { toRebC := hP.toRebC.move hs hm24 hblk (List.mem_cons_of_mem _ hm24) hdf2
                                    fun j hj => hk j (List.mem_append_right _ hj)
                                   perm := by rw [h24]; exact hperm.cons _
                                   cos := hP.cos
                                   recs := hP.recs.move fun u hu => hold u (by omega)
                                   rows := hP.rows.same hs fun c hc => hperm.mem_iff.mpr
                                    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ hc)))
                                   item := hP.item.move hs (hperm.mem_iff.mpr (List.mem_cons_of_mem _
                                    (List.mem_map_of_mem (f := Coset.blk) (List.mem_append_right _
                                      (List.mem_singleton_self (⟨i, r, q⟩ : Coset)))))) fun j hj => hk j ?_ },
        by omega, ha, (hk 52 (by decide)).trans h52, (hk 53 (by decide)).trans h53⟩
      revert j
      decide
    · rcases h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))

sym_walk wNG := run code jtR cutsR 458 nG.S

/-- **After the growth.** -/
theorem nG_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nG (AtNG rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nP
      (AtNP rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNG ⟨trivial, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (to_nP hS hW hA (by decide +kernel) (by decide) hm hpc
    (L₀ := 18446744073709551576) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA.p), trivial⟩

sym_walk wNP := run code jtR cutsR 427 nP.S

/-- **The store of the record.** -/
theorem nP_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nP (AtNP rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ i', i < i' ∧ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nL
      (AtNL rt σ0 m0 N start deep maxG nl n ps i') g st' (rtRel σ0.own)) st := by
  have hc : Std1 nP = true := by decide +kernel
  obtain ⟨L, cap, cs, r, q, hP, hroom, h42, h52, h53, h33⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsR) (jt := jtR) wNP ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 [(52, .bin .add .W64 (.var 52) (.lit 1)), (53, .bin .add .W64 (.lit 48) (.var 53))] nP nL 7 wNP.S0
      [(0, 0, 608), (7, 0, 48)] = true := by decide +kernel
  have e52 : (Sym.bin .add .W64 (.var 52) (.lit 1)).eval (nP.envAt k g st.data) = BitVec.ofNat 64 (cs.length + 1) :=
    add_ev (env := nP.envAt k g st.data) (a := .var 52) (b := .lit 1) (n := 1) h52 rfl
  have e53 : (Sym.bin .add .W64 (.lit 48) (.var 53)).eval (nP.envAt k g st.data) =
      BitVec.ofNat 64 (48 * (cs.length + 1) + 40) := by
    rw [add_ev (env := nP.envAt k g st.data) (a := .lit 48) (b := .var 53) (m := 48) rfl h53]
    exact congrArg _ (by omega)
  have h1 := hP.store hW hS hA hc rfl h33 hroom hm (edgeOk2_within hok)
    (vs := [.var 46, .var 47, .var 48, .var 49, .var 50, .var 51]) (by decide +kernel) rfl
    (g' := gOf [(52, .bin .add .W64 (.var 52) (.lit 1)), (53, .bin .add .W64 (.lit 48) (.var 53))]
      (nP.envAt k g st.data))
    (fun j hj => ghostsKept_gOf (by decide +kernel) hj) h42 e52 e53
  exact .done _ ⟨i + r, by have := hP.item.run.1; omega, _, to_edge (B := nL) hA hc hm hpc hok (by decide +kernel)
    (by decide +kernel) rfl rfl (by decide +kernel) (al := []) rfl (fun p hp => by cases hp) (fresh2_none (by decide))
    ⟨⟨L, cap, _, h1⟩, hP.item.g43, hP.item.g44, hP.item.g45⟩⟩

/-- **The loop over the cosets.** -/
theorem cosets_run (hp : Placed code k) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hnext : NextSpec rt Sn) (hSn : Sn + 608 ≤ S) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0)
    (hfew : ps.length < 2 ^ 51) : ∀ f i, ps.length < i + f → ∀ g st,
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nL (AtNL rt σ0 m0 N start deep maxG nl n ps i) g st (rtRel σ0.own) →
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nE
      (AtNE rt σ0 m0 N start deep maxG nl n ps) g st' (rtRel σ0.own)) st
  | 0, i, hf, g, st, hA => by
    obtain ⟨⟨L, cap, cs, hI⟩, -⟩ := hA.p
    have := hI.cos.get.1
    have := length_subsOf ps (N - deep)
    omega
  | f + 1, i, hf, g, st, hA => by
    have hS : 608 ≤ S := by omega
    have hgg : deep - start < 64 := by
      have := hW.N_le
      have := hW.deep_le
      omega
    have back : ∀ g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nP (AtNP rt σ0 m0 N start deep maxG nl n ps i) g st
        (rtRel σ0.own) → Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g,
          At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) nE (AtNE rt σ0 m0 N start deep maxG nl n ps) g st'
            (rtRel σ0.own)) st := fun g st h =>
      Eventually.bind (nP_step hp hS hW h) fun _ ⟨i', hi, g, h⟩ =>
        cosets_run hp hres hSr hnext hSn hW hfew f i' (by omega) g _ h
    refine Eventually.bind (nL_step hp hnext hSn hW hgg hA) fun _ h => ?_
    rcases h with ⟨g, h⟩ | h
    swap
    · exact .done _ (.inl h)
    refine Eventually.bind (nB_step hp hres hSr hW hfew h) fun _ h => ?_
    rcases h with h | ⟨g, h⟩ | ⟨g, h⟩ | h
    · exact .done _ (.inr h)
    · exact back g _ h
    · exact Eventually.bind (nG_step hp hS hW h) fun _ ⟨g, h⟩ => back g _ h
    · exact .done _ (.inl h)

end

#guard_axioms cosets_run

end

end ProverAsm.Commit.X64.Rows
