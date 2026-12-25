module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.KitP
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Contract

/-!
# `quicksort`'s partitions: a leaf or a call into a cut

`WCut B ws al`: a cut of `qcut`, with the windows `ws` and the aliases `al`. `leafQ`: a leaf into it.
`callee_pre`: what every callee of a cut without windows has at its entry. `sort_call`: a call of a sort
(`SortBcPost`) on the middle part of the slice.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-- A cut with the windows `ws` past the frame and the GOT slot, and the aliases `al`. -/
structure WCut (B : Cut2) (ws : List (Nat × Nat)) (al : List (Sym × Nat × Int)) : Prop where
  rs : B.rs = rs0 ++ ws
  ro : B.ro = [1]
  born : B.born = (List.range ws.length).map (2 + ·)
  bounds : B.bounds = []
  dirty : B.dirty = [(0, 0, F)]
  labels : B.labels = labels0
  aliases : B.aliases = al

theorem wcut_q (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (rs : List (Nat × Nat))
    (al : List (Sym × Nat × Int)) (ret : Nat) : WCut (qcut i regs w rs al [] ret) rs al :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem WCut.frame {B : Cut2} {ws : List (Nat × Nat)} {al : List (Sym × Nat × Int)} (h : WCut B ws al) :
    Kit.FrameCut F B :=
  ⟨by rw [h.rs]; rfl, fun q hq => by rw [h.dirty] at hq; exact List.mem_singleton.mp hq⟩

/-- **At a cut**, for some ghosts, with the facts `Q`. -/
abbrev AtQ [Host] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (k : Nat) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 F (Kit.Out F σ S m0) (Hv m0) B (Kit.Pq F rt σ S m0 B Q) g st

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {A B : Cut2}
  {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
  {wsA ws : List (Nat × Nat)} {alA al : List (Sym × Nat × Int)}

/-- The GOT slot's address at a cut. -/
theorem WCut.got (hAc : WCut A wsA alA)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st) : g 18 = gotAddr "memcpy" :=
  got_at hA (by rw [hAc.labels]; rfl) (by rw [hAc.rs]; rfl)

/-- **A leaf into a cut with windows**: each an entry or more of the slice or the scratch, pairwise
apart. -/
theorem leafQ (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hcA : Kit.FrameCut F A) (e18 : g 18 = gotAddr "memcpy")
    (hBc : WCut B ws al) (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (Kit.writable F A) = true)
    (h18 : sv σ' 18 = .var 18)
    (hw : ∀ w ∈ ws, 0 < w.2 ∧ InVS m0 xs (gOf σ' (A.envAt k g st.data) w.1, w.2))
    (hap : ws.Pairwise fun a b => Apart (gOf σ' (A.envAt k g st.data) a.1) a.2
      (gOf σ' (A.envAt k g st.data) b.1) b.2)
    (hal : AllOf (fun q => q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2) al)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Kit.Out F σ S m0) (Hv m0) B (Kit.Pq F rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s :=
  leafW hb hS hA hcA hBc.frame hBc.rs hBc.ro hBc.born hBc.bounds (by rw [hBc.dirty]; exact List.mem_singleton_self _)
    hm hpc hok e18 h18 hw hap (by rw [hBc.aliases]; exact hal) hQ

/-- A leaf into a cut without windows. -/
theorem leafN (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hcA : Kit.FrameCut F A) (e18 : g 18 = gotAddr "memcpy")
    (hBc : WCut B [] []) (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (Kit.writable F A) = true)
    (h18 : sv σ' 18 = .var 18) (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Kit.Out F σ S m0) (Hv m0) B (Kit.Pq F rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s :=
  leafQ hb hS hcA e18 hBc hA hm hpc hok h18 (fun w hw => by cases hw) List.Pairwise.nil trivial hQ

/-! ## Calls -/

/-- **A callee's entry**, from a cut without windows: the runtime's precondition below the frame, the
direction flag clear, RSP the frame's base, data memory kept. -/
theorem callee_pre (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {S' : Nat} (hS' : S' + F ≤ S) (hAc : WCut A [] alA)
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hww : writesWithin Sy (Kit.writable F A) = true)
    (hrsp0 : Sy.reg .rsp = some (.ptr 0 0)) :
    RtPre rt S' σ s.data ∧ s.data.df = false ∧ rspOf s.data = rspOf m0 - BitVec.ofNat 64 F ∧
      Kept m0.dmem s.data.dmem := by
  obtain ⟨hdf, hinv, -, -, -, -⟩ := hA.p
  have hbv : Kit.BornVS m0 A g := fun r hr => by rw [hAc.born] at hr; cases hr
  have hrsp := Kit.rsp_at hA hAc.frame hm hrsp0
  have hk01 : Kept m0.dmem s.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  exact ⟨Kit.callee_rtPre hb hS' hrsp hk01 (Kit.keeps_leaf hb hS hA hAc.frame hbv hm hww)
    (Kit.inv_leaf hb hS hA hAc.frame hbv hm hww hinv), (ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf, hrsp, hk01⟩

/-- A byte of the slice or the scratch that a call does not name is kept. -/
theorem vs_call (hb : Base rt S σ xs rm m0) {S' : Nat} (hS' : S' + F ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) (hk01 : Kept m0.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hso : SameOutside d1.dmem d2.dmem
      (fun a => σ.own a ∨ scratch d1 S' a ∨ G a ∨ (d1.dmem.get? a).isNone)) {a : BitVec 64} (ha : Kit.VS m0 a)
    (hG : ¬G a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hso a fun h => ?_
  rcases h with h | h | h | h
  · exact (Kit.VS.ok (F := F) hb ha).1 h
  · exact (Kit.VS.ok (F := F) hb ha).2.1 (Kit.callee_scratch hb hS' hrsp h).2.2
  · exact hG h
  · have := hk01 a (Kit.VS.mapped hb ha)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- The slice in three parts, `P` before the entries `C`, `R` after. -/
def Sl (m0 : MachineData) (d : DataMem) (P C R : List Ent) : Prop :=
  ElemsAt EntAt 32 d (Vo m0 0) P ∧ ElemsAt EntAt 32 d (Vo m0 (32 * P.length)) C ∧
    ElemsAt EntAt 32 d (Vo m0 (32 * (P.length + C.length))) R

omit [Host] in
theorem sl_of {d : DataMem} {P C R : List Ent} (h : ElemsAt EntAt 32 d (reg m0 .rdi) (P ++ C ++ R)) :
    Sl m0 d P C R := by
  have h' : ElemsAt EntAt 32 d (Vo m0 0) (P ++ C ++ R) := by rw [vo0]; exact h
  obtain ⟨h1, h2⟩ := elems_sep h'
  obtain ⟨h3, h4⟩ := elems_sep h1
  rw [Nat.zero_add] at h2 h4
  rw [List.length_append] at h2
  exact ⟨h3, h4, h2⟩

omit [Host] in
theorem Sl.all {d : DataMem} {P C R : List Ent} (h : Sl m0 d P C R) :
    ElemsAt EntAt 32 d (reg m0 .rdi) (P ++ C ++ R) := by
  have := elems_app (elems_app h.1 h.2.1 (by omega)) h.2.2 (by rw [List.length_append]; omega)
  rwa [at_zero] at this

omit [Host] in
/-- The slice where its bytes are kept. -/
theorem Sl.keep {d d' : DataMem} {P C R : List Ent} (h : Sl m0 d P C R) {n : Nat}
    (hl : P.length + C.length + R.length = n) (hk : ∀ o < 32 * n, d'.get? (Vo m0 o) = d.get? (Vo m0 o)) :
    Sl m0 d' P C R :=
  ⟨elems_keep h.1 fun j _ h2 => hk j (by omega), elems_keep h.2.1 fun j _ h2 => hk j (by omega),
    elems_keep h.2.2 fun j _ h2 => hk j (by omega)⟩

/-- **A call of a sort** on the middle part `M` of the slice with the scratch, from a cut without windows
to the next: the part is a permutation of itself after it. -/
theorem sort_call (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hK : 0 < Kn m0) {S' : Nat} (hS' : S' + F ≤ S) {l : Label}
    {Pc : MachineData → Prop} {P M R : List Ent}
    (hspec : Spec (Kraken.label! l) Pc (SortBcPost rt S' σ M)) (hAc : WCut A [] alA) (hBc : WCut B [] [])
    (hA : At2 k m0 F (Kit.Out F σ S m0) (Hv m0) A (Kit.Pq F rt σ S m0 A Q) g st)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hrsp0 : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k s (.call l i)) (hi : B.i = i) {σ' : List (Nat × Sym)}
    {p : Nat} (hok : callOk2 σ' [] [] A B p Sy (Kit.writable F A) [] [] = true) (h18 : sv σ' 18 = .var 18)
    (hv : Sl m0 s.data.dmem P M R) (hlen : P.length + M.length + R.length = xs.length)
    (hrdi : reg s.data .rdi = Vo m0 (32 * P.length)) (hrdx : reg s.data .rdx = reg m0 .rdx)
    (hrcx : reg s.data .rcx = reg m0 .rcx) (hPc : Pc s.data)
    (hQ' : ∀ (d2 : MachineData) (M' : List Ent), M'.Perm M → Sl m0 d2.dmem P M' R →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (AtQ rt σ S m0 k B Q') s := by
  obtain ⟨hww, hfx⟩ := Kit.ww_of_callOk2 hok
  obtain ⟨-, -, hrsp, hk01⟩ := callee_pre hb hS hS' hAc hA hm hww hrsp0
  have e17' : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F := by
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]; exact Kit.base17 hA
  have e18' : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy" := by
    show (sv σ' 18).eval _ = _
    rw [h18]; exact hAc.got hA
  obtain ⟨hreg, hba⟩ := win_regs hb hBc.rs hBc.ro hBc.born e17' e18' (fun w hw => by cases hw) List.Pairwise.nil
  have hG : ∀ {a}, SlScr s.data M.length a → InRange (Vo m0 (32 * P.length)) (32 * M.length) a ∨
      InRange (To m0 0) (32 * Kn m0) a := fun h => by
    unfold SlScr at h; rwa [hrdi, hrdx, hrcx, ← to0] at h
  refine Eventually.mono (Kit.call_at (Stp := fun _ => False) hb hS hS' hA hAc.frame hBc.frame
    (by rw [hBc.dirty]; exact List.mem_singleton_self _) hBc.bounds hm hrsp hpc
    (Qc := SortBcPost rt S' σ M) (fun m1 h => (hspec m1 h).mono fun _ h => .inl h) hPc hi hok
    (G := SlScr s.data M.length)
    (fun a h => (hG h).elim (fun h => Kit.InVS.vs hb (v_win hb (by omega)) h)
      fun h => .inr (by rwa [to0] at h))
    (fun r b n hr hbn => by rw [hAc.born] at hbn; cases hbn) (fun a ⟨q, hq, _⟩ => by cases hq)
    (fun _ ⟨_, hpost, _, _, hdf2, hh2⟩ => ⟨hpost, hdf2, hh2⟩) hreg hba
    (fun _ _ q hq => by rw [hBc.aliases] at hq; cases hq) ?_) fun _ h => h.elim id False.elim
  intro d2 ⟨ys, hpost, hys, hperm, _, _⟩ _ hso
  have hl := hperm.length_eq
  have kept : ∀ o < 32 * xs.length, (o < 32 * P.length ∨ 32 * (P.length + M.length) ≤ o) →
      d2.dmem.get? (Vo m0 o) = s.data.dmem.get? (Vo m0 o) := fun o ho hout =>
    vs_call hb hS' hrsp hk01 hso (v_vs hb ho) fun h => by
      rcases hG h with h | h
      · have := v_in hb (by omega) ho h; omega
      · exact v_not_t hb (by omega) (by omega) ho h
  refine hQ' d2 ys hperm ⟨elems_keep hv.1 fun j _ h2 => kept j (by omega) (.inl (by omega)),
    by rw [← hrdi]; exact hys, ?_⟩
  rw [hl]
  exact elems_keep hv.2.2 fun j h1 h2 => kept j (by omega) (.inr h1)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
