module

public import ProverAsm.Bus.X64.Table.Jobs.ExpMsg
public import ProverAsm.Bus.X64.Table.Jobs.EntFin
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: its calls of `entries`

The callee's stack is below the frame: `Low`. `Did` with `Low` among the bytes that it writes keeps what the code reads, its own other bytes and the frame's words (`readL`, `ownL`, `FV.didL`).
`ent_call` is one call.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (EntG EntMem TermAt ValAt entries_run offs)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- The stack below the frame. -/
def Low (x : Cx) (a : BitVec 64) : Prop := scratchRet x.m0 x.S a ∧ a.toNat + x.fsz < (rspOf x.m0).toNat

def entSym : Label := "_RNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck6expands0_0B5_"

/-- The executor on a call, RSP at a region's end. -/
def callOk (i : Nat) (lb : Label) : Bool :=
  match run Closure6Closure0Closure1.code (jumpTable Closure6Closure0Closure1.code) [] i (init [8] [(.rsp, .ptr 0 8)]) with
  | some [⟨[], S, .call l j⟩] => decide (l = lb) && decide (j = i + 1) && sameRegs (init [8] [(.rsp, .ptr 0 8)]) S [.rsp] && decide (S.reg .rsp = some (.ptr 0 0)) && writesWithin S [(0, 0, 8)]
  | _ => false

def callCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What `entries` reads besides the columns' values: `EntMem` without these and without the output. The columns are among `used`. -/
structure EntSt [Kraken.Labels] (x : Cx) (y : EntG) (used : List Nat) : Prop where
  oE : Obj x (off y.ent 8) 24
  oL : Obj x (off y.linV 8) 16
  oF : Obj x (off y.form 32) 16
  oR : Obj x (off y.rightsV 8) 16
  e0 : WAt x.m0.dmem (off y.ent 8) 0 y.linV
  e8 : WAt x.m0.dmem (off y.ent 8) 8 y.form
  e16 : WAt x.m0.dmem (off y.ent 8) 16 y.rightsV
  l0 : WAt x.m0.dmem (off y.linV 8) 0 y.linP
  l8 : WAt x.m0.dmem (off y.linV 8) 8 (BitVec.ofNat 64 y.s.lin.length)
  f0 : WAt x.m0.dmem (off y.form 32) 0 y.groupsP
  f8 : WAt x.m0.dmem (off y.form 32) 8 (BitVec.ofNat 64 y.s.groups.length)
  r0 : WAt x.m0.dmem (off y.rightsV 8) 0 y.rightsP
  r8 : WAt x.m0.dmem (off y.rightsV 8) 8 (BitVec.ofNat 64 y.s.groups.length)
  linLt : y.s.lin.length < 2 ^ 64
  lin : ∀ i < y.s.lin.length, TermAt x (off y.linP (256 * i)) (y.s.lin.getD i default).1 (y.lw i) ∧ (y.s.lin.getD i default).1 < y.n ∧ (y.s.lin.getD i default).1 ∈ used
  grp : ∀ g < y.s.groups.length, (Obj x (off y.groupsP (32 * g)) 8 ∧ WAt x.m0.dmem (off y.groupsP (32 * g)) 0 (BitVec.ofNat 64 (y.group g).1)) ∧ ((y.group g).1 < y.n ∧ (y.group g).1 ∈ used) ∧
    (Obj x (off y.rightsP (24 * g + 8)) 16 ∧ WAt x.m0.dmem (off y.rightsP (24 * g + 8)) 0 (y.rightP g) ∧ WAt x.m0.dmem (off y.rightsP (24 * g + 8)) 8 (BitVec.ofNat 64 (y.group g).2.length)) ∧
    (y.group g).2.length < 2 ^ 64 ∧ ∀ i < (y.group g).2.length, TermAt x (off (y.rightP g) (256 * i)) ((y.group g).2.getD i default).1 (y.rw g i) ∧ ((y.group g).2.getD i default).1 < y.n ∧ ((y.group g).2.getD i default).1 ∈ used
  tbl : TblAt Ent.tblE x
  nLt : y.n < 2 ^ 52

end

public section

theorem calls_ok : (callOk 355 entSym && callOk 362 entSym) = true := by decide +kernel

/-! ## A stretch that also writes below the frame -/

section
variable {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState}

theorem readL (hD : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) (hW : ∀ a, W a → x.O a ∨ Low x a) {a : BitVec 64} (ha : x.R a) : st'.data.dmem.get? a = st.data.dmem.get? a := hD.same a fun hn ↦ by
  rcases hn with hn | ⟨q, hq, hn⟩
  · exact (hW a hn).elim (h.reads a ha).2.2 fun h' ↦ (h.reads a ha).2.1 h'.1
  · exact (h.reads a ha).2.1 (frR_scr h (hL q hq) hn)

theorem FV.didL {o : Nat} {v : BitVec 64} (hf : FV x st.data o v) (hD : Did x pc ch L W st st') (h : Good x) (hz : x.fsz = 1912) (hW : ∀ a, W a → x.O a ∨ Low x a) (ho : (offL L (32 + o) && decide (o ≤ 1880)) = true) : FV x st'.data o v := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ho
  refine Eq.trans ?_ hf
  have h1 := h.rsp; have h2 := h.room
  have eb : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  show word _ _ = word _ _
  unfold word
  rw [loadInt_congr fun i hi ↦ hD.same _ fun hn ↦ ?_]
  have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - x.fsz + (32 + o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), eb]
  rcases hn with hn | ⟨q, hq, hn⟩
  · rcases hW _ hn with hn | hn
    · refine (h.owns _ hn).2 ((h.scrR _).2 ?_)
      rw [e]
      omega
    · have := hn.2
      rw [e] at this
      omega
  · have := List.all_eq_true.1 ho.1 q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    unfold FrR at hn
    rw [e] at hn
    omega

theorem stk_some (h : Good x) {a : BitVec 64} (ha : scratchRet x.m0 x.S a) : (x.m0.dmem.get? a).isSome := by
  have := h.stk.2.2 (a - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat ha
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show rspOf x.m0 - BitVec.ofNat 64 x.S + (a - (rspOf x.m0 - BitVec.ofNat 64 x.S)) = a by rw [BitVec.add_comm, BitVec.sub_add_cancel]] at this

/-- The code's own bytes are off the stack below the frame. -/
theorem low_own (h : Good x) {a : BitVec 64} (ha : x.O a) : ¬ Low x a := fun h' ↦ (h.owns a ha).2 h'.1
end

variable [Host] {x : Cx} {k ke : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- **A call**, from the instruction to the callee's entry. -/
theorem call_m (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {i : Nat} {lb : Label} (hc : callOk i lb = true) (A : AtX x k i st) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! lb → retOf st'.data = Host.addrOf (k + (i + 1)) → rspOf st'.data = rspOf x.m0 - 1888#64 → (∀ r, r ≠ .rsp → st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.df = st.data.df →
      Kept st.data.dmem st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (InRange (rspOf x.m0 - 1888#64) 8) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have h1 := hg.rsp; have h2 := hg.room; have h3 := A.fsz
  let b := rspOf x.m0 - 1888#64
  have eb : b.toNat = (rspOf x.m0).toNat - 1888 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1888 ≤ _; omega)
  have es : rspOf st.data = b + 8#64 := A.rsp.trans (by show _ = rspOf x.m0 - 1888#64 + 8#64; bv_omega)
  unfold callOk at hc
  split at hc
  · rename_i S l j hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h4⟩, h5⟩, h6⟩ := hc
    let env : Env := Env.ofMachine st.data [(b, 8)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec
    have hin : ∀ t < 8, scratchRet x.m0 x.S (b + BitVec.ofNat 64 t) := fun t ht ↦ (hg.scrR _).2 (by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), eb]; omega)
    have hm : Match env (init [8] [(.rsp, .ptr 0 8)]) st.data := by
      refine match_init (fun r hr ↦ rfl) (fun r v hv ↦ ?_) rfl (fun r n hn ↦ ?_) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl
      · rw [List.lookup_cons] at hv
        split at hv
        · rename_i hr
          cases hv
          rw [Reg64.eq_of_beq hr]
          exact es
        · cases hv
      · match r, hn with
        | 0, hn => cases hn; exact ⟨b, rfl⟩
    have wf : env.WFRo := by
      refine ⟨fun r a n hb ↦ ?_, fun r a n hb t ht ↦ ?_, fun r r' a a' n n' _ hne hb hb' ↦ ?_⟩
      · match r, hb with
        | 0, hb => cases hb; show b.toNat + 8 ≤ _; omega
      · match r, hb with
        | 0, hb => cases hb; exact A.kept _ (stk_some hg (hin t ht))
      · match r, r', hb, hb' with
        | 0, 0, _, _ => exact absurd rfl hne
    refine walk_thenR (Rd := x.Rd) (Wr := x.Wr) (fun s P h ↦ .single (hlift s P h)) hpl hw wf ⟨rfl, trivial⟩ (fun r a n hb t ht ↦ ?_) (fun r a n hb _ t ht ↦ ?_) A.pc hm ⟨fun st' ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    · match r, hb with
      | 0, hb => cases hb; exact .inr (.inr (hin t ht))
    · match r, hb with
      | 0, hb => cases hb; exact .inr (hin t ht)
    · refine cont st' hpc.1 hpc.2 ((hm'.regs .rsp _ h5).trans (BitVec.add_zero _)) (fun r hr ↦ ?_) hm'.df (hm'.kept_ro wf) ((hm'.sameOutside_within wf h6).mono fun a ⟨q, hq, c, n, hb, h7, h8⟩ ↦ ?_)
      · have h7 := List.all_eq_true.mp h4 r (by cases r <;> simp [allRegs])
        rcases Bool.or_eq_true _ _ ▸ h7 with h7 | h7
        · obtain ⟨q, hq, he⟩ := List.any_eq_true.1 h7
          obtain rfl := List.mem_singleton.1 hq
          exact absurd (Reg64.eq_of_beq he).symm hr
        · split at h7
          · rename_i v v' h8 h9
            rw [hm'.regs r _ h9, hm.regs r _ h8, of_decide_eq_true h7]
          · cases h7
      · obtain rfl := List.mem_singleton.1 hq
        cases hb
        exact (Sym.inRange_iff (show b.toNat + 8 ≤ 2 ^ 64 by omega)).2 ⟨h7, h8⟩
  · cases hc

/-- **One call of `entries`.** -/
theorem ent_call (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (hpe : Placed ExpandClosure2.code ke) {i : Nat} (hc : callOk i entSym = true) (A : AtX x k i st) (hS : 1928 ≤ x.S)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (df : st.data.df = false) {y : EntG} {used : List Nat} (E : EntSt x y used) (oV : WObj x y.vals (64 * y.n)) (aV : y.vals.toNat % 32 = 0) (oO : WObj x y.out (192 * y.s.width))
    (aO : y.out.toNat % 32 = 0) (ap : Apart y.out (192 * y.s.width) y.vals (64 * y.n)) (V : ∀ c ∈ used, c < y.n → ValW st.data.dmem (off y.vals (64 * c)) (y.kw c)) (hw : y.s.width < 2 ^ 64)
    (hdi : reg st.data .rdi = y.ent) (hsi : reg st.data .rsi = y.vals) (hdx : reg st.data .rdx = BitVec.ofNat 64 y.n) (hcx : reg st.data .rcx = y.out) (h8 : reg st.data .r8 = BitVec.ofNat 64 y.s.width) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + (i + 1))) callCh [(0, 32)] (fun a ↦ InRange y.out (192 * y.s.width) a ∨ Low x a) st st' → (∀ j < y.s.width, VecW st'.data.dmem (off y.out (192 * j)) (y.entF j)) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have h1 := hg.rsp; have h2 := hg.room; have h3 := A.fsz; have h4 := hg.al
  refine call_m hlift hpl hc A fun s1 p1 r1 sp1 g1 d1 k1 m1 ↦ ?_
  have eb : (rspOf x.m0 - 1888#64).toNat = (rspOf x.m0).toNat - 1888 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1888 ≤ _; omega)
  have es : (rspOf s1.data).toNat = (rspOf x.m0).toNat - 1888 := by rw [sp1, eb]
  have i1 : ∀ a, InRange (rspOf x.m0 - 1888#64) 8 a → (rspOf x.m0).toNat - 1888 ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 1880 := fun a ha ↦ by
    have := (Sym.inRange_iff (show (rspOf x.m0 - 1888#64).toNat + 8 ≤ 2 ^ 64 by omega)).1 ha
    omega
  have sc : ∀ a, InRange (rspOf x.m0 - 1888#64) 8 a → scratchRet x.m0 x.S a := fun a ha ↦ (hg.scrR a).2 (by have := i1 a ha; omega)
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (m1 a fun h ↦ (hg.reads a ha).2.1 (sc a h)).trans (hR a ha)
  have O1 : ∀ a, x.O a → s1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ m1 a fun h ↦ (hg.owns a ha).2 (sc a h)
  have K1 : Kept x.m0.dmem s1.data.dmem := A.kept.trans k1
  let x' : Cx := { m0 := s1.data, S := 40, fsz := 40, R := fun q ↦ x.R q ∨ InRange y.vals (64 * y.n) q, O := InRange y.out (192 * y.s.width) }
  have scr' : ∀ q, scratchRet s1.data 40 q ↔ (rspOf x.m0).toNat - 1928 ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat - 1880 := fun q ↦ by
    have := ProverX64V3Clmul.KeccakGkr.scratchRet_iff (m := s1.data) (S := 40) (p := q) (by omega) (by omega)
    rw [this]
    omega
  have sub' : ∀ q, scratchRet s1.data 40 q → scratchRet x.m0 x.S q := fun q hq ↦ (hg.scrR q).2 (by have := (scr' q).1 hq; omega)
  have hg' : Good x' := by
    refine ⟨⟨by show 40 ≤ (rspOf s1.data).toNat; omega, by show (rspOf s1.data).toNat + 8 ≤ _; omega, fun t ht ↦ ?_⟩, by show (rspOf s1.data).toNat % 16 = 8; omega, Nat.le_refl _, d1.trans df, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have e1 : (rspOf s1.data - 40#64).toNat = (rspOf s1.data).toNat - 40 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 40 ≤ _; omega)
      have ht : t < 48 := ht
      refine K1 _ (stk_some hg (sub' _ ((scr' _).2 ?_)))
      show _ ≤ (rspOf s1.data - 40#64 + BitVec.ofNat 64 t).toNat ∧ _
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e1]
      omega
    · rcases hq with hq | hq
      · have := hg.reads q hq
        exact ⟨K1 _ this.1, fun h ↦ this.2.1 (sub' q h), fun h ↦ this.2.2 (obj_in oO h)⟩
      · have := hg.owns q (obj_in oV hq)
        exact ⟨K1 _ this.1, fun h ↦ this.2 (sub' q h), fun h ↦ apart_not ap h hq oV.1 oO.1⟩
    · have := hg.owns q (obj_in oO hq)
      exact ⟨K1 _ this.1, fun h ↦ this.2 (sub' q h)⟩
  have hlift' : ∀ s P, step1Acc x'.Rd x'.Wr Host.exe s P → tr s P := fun s P h ↦ hlift s P (Kraken.Effects.AllAcc.mono
    (fun q hq ↦ hq.elim (fun hq ↦ hq.elim .inl fun hq ↦ .inr (.inl (obj_in oV hq))) fun hq ↦ hq.elim (fun hq ↦ .inr (.inl (obj_in oO hq))) fun hq ↦ .inr (.inr (sub' q hq)))
    (fun q hq ↦ hq.elim (fun hq ↦ .inl (obj_in oO hq)) fun hq ↦ .inr (sub' q hq)) h)
  have ob : ∀ {a : BitVec 64} {m : Nat}, Obj x a m → Obj x' a m := fun h ↦ ⟨h.1, h.2.1, fun i hi ↦ .inl (h.2.2 i hi)⟩
  have wa : ∀ {a : BitVec 64} {m o : Nat} {v : BitVec 64}, Obj x a m → WAt x.m0.dmem a o v → o + 8 ≤ m → WAt s1.data.dmem a o v := fun h w ho ↦ w.of_agree fun i hi ↦ R1 _ (h.2.2 _ (by omega))
  have tm : ∀ {a : BitVec 64} {c : Nat} {w : Nat → F192}, TermAt x a c w → TermAt x' a c w := fun h ↦ ⟨ob h.obj, h.al, wa h.obj h.col (by decide), VecW.of_agree h.coef fun j hj ↦ R1 _ (by
    have := h.obj.2.2 (64 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩
  have va : ∀ c, c < y.n → c ∈ used → ValAt x' (off y.vals (64 * c)) (y.kw c) := fun c hc hu ↦ by
    have oc := oV.part (o := 64 * c) (m := 64) (by decide) (by omega)
    refine ⟨⟨oc.1, by decide, fun i hi ↦ .inr (in_sub (o := 64 * c) (m := 64) oV.1 (by decide) (by omega) (inRange_ofNat hi (by decide)))⟩, ?_, fun l hl ↦ ((V c hu hc) l hl).of_agree fun i hi ↦ O1 _ (oc.2.2 _ (by omega))⟩
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oV.1 (by omega)]
    omega
  have M : EntMem x' y := by
    refine ⟨ob E.oE, ob E.oL, ob E.oF, ob E.oR, wa E.oE E.e0 (by decide), wa E.oE E.e8 (by decide), wa E.oE E.e16 (by decide), wa E.oL E.l0 (by decide), wa E.oL E.l8 (by decide), wa E.oF E.f0 (by decide), wa E.oF E.f8 (by decide),
      wa E.oR E.r0 (by decide), wa E.oR E.r8 (by decide), E.linLt, fun i hi ↦ ?_, fun g hg ↦ ?_, ?_, by have := E.nLt; omega, ?_, aO⟩
    · obtain ⟨a, b, c⟩ := E.lin i hi
      exact ⟨tm a, b, va _ b c⟩
    · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, d, e⟩ := E.grp g hg
      refine ⟨⟨ob a1, wa a1 a2 (by decide)⟩, ⟨b1, va _ b1 b2⟩, ⟨ob c1, wa c1 c2 (by decide), wa c1 c3 (by decide)⟩, d, fun i hi ↦ ?_⟩
      obtain ⟨a, b, c⟩ := e i hi
      exact ⟨tm a, b, va _ b c⟩
    · exact ⟨ob E.tbl.obj, E.tbl.al, fun i hi ↦ (R1 _ (E.tbl.obj.2.2 i hi)).trans (E.tbl.bytes i hi)⟩
    · exact ⟨oO.1, oO.2.1, fun i hi ↦ inRange_ofNat hi (by have := oO.1; unfold NoWrap at this; omega)⟩
  refine entries_run hlift' hpe hg' rfl M rfl (p1.trans (hpe.label (j := 0) rfl)) ((g1 _ (by decide)).trans hdi) ((g1 _ (by decide)).trans hsi) ((g1 _ (by decide)).trans hdx) ((g1 _ (by decide)).trans hcx) ((g1 _ (by decide)).trans h8) hw
    fun s2 p2 sp2 c2 d2 k2 m2 v2 ↦ cont s2 ⟨p2.trans r1, fun r hr ↦ ?_, d2.trans df.symm, k1.trans k2, fun a ha ↦ ?_⟩ v2
  · by_cases hsp : r = .rsp
    · subst hsp
      refine sp2.trans (Eq.trans ?_ A.rsp.symm)
      show rspOf s1.data + 8#64 = _
      rw [sp1]
      bv_omega
    · exact (c2 r (by cases r <;> first | rfl | exact absurd rfl hsp | exact absurd (by simp [callCh]) hr)).trans (g1 r hsp)
  · have ha : ¬ InRange y.out (192 * y.s.width) a ∧ ¬ Low x a ∧ ¬ FrR x 0 32 a := ⟨fun h ↦ ha (.inl (.inl h)), fun h ↦ ha (.inl (.inr h)), fun h ↦ ha (.inr ⟨_, List.mem_singleton.2 rfl, h⟩)⟩
    have fr0 : scratchRet x.m0 x.S a → (rspOf x.m0).toNat - 1880 ≤ a.toNat := fun h ↦ by
      by_contra hlt
      by_cases hb : a.toNat + 1912 < (rspOf x.m0).toNat
      · exact ha.2.1 ⟨h, by rw [h3]; exact hb⟩
      · refine ha.2.2 ?_
        unfold FrR
        omega
    refine (m2 a fun h ↦ h.elim ha.1 fun h ↦ ?_).trans (m1 a fun h ↦ ?_)
    · have h5 : scratchRet s1.data 40 a := LibcWitness.scratch_scratchRet h
      have := fr0 (sub' a h5)
      have := (scr' a).1 h5
      omega
    · have := fr0 (sc a h)
      have := i1 a h
      omega

end

end ProverAsm.Bus.X64.Table.Exp
