import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Col
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.LateUse
import ProverAsm.Contract.Layout.BuildCallees
import ProverAsm.Heavy

/-!
# The tables' columns become claims

- `ColUse`: what this part of the code calls and reads.
- `col_room`: 5841 to 5854, the claims' `Vec` is at 240 with room for 204 more.
- `all_columns`: 5841 to 5976, the claims are the bus's and those of each table's columns but the virtual ones (`colsAt … 6 0`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Layout (NCommittedSpec)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear RoAt)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

/-- The read-only data: the tables' vtables up to the function of their number of columns, and the tables' first columns. -/
def colRo [Kraken.Labels] : List (BitVec 64 × Nat) := (addrOf basesL, 48) :: (List.range 6).map fun t ↦ (addrOf (tabVt t).vtable, 32)

/-- **What this part of the code calls and reads.** -/
structure ColUse [Host] (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  reserve : Runtime.ReserveStopFor Runtime.AllocAbort coreReserveSym 56 8 rt Sr
  count : NCommittedSpec
  ro : RoAt S σ T pool wp tb cell sc blocks [] m0 colRo
  bases : ∀ t < 6, ProverAsm.Runtime.WordAt m0.dmem (addrOf basesL + BitVec.ofNat 64 (8 * t)) 8 (baseOf t)
  slots : ∀ t < 6, ProverAsm.Runtime.WordAt m0.dmem (addrOf (tabVt t).vtable + BitVec.ofNat 64 24) 8 (Kraken.label! (tabVt t).nCommitted).toBitVec.toNat

theorem colRo_pos [Kraken.Labels] : ∀ r ∈ colRo, 0 < r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact show 0 < 48 by decide
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
    exact show 0 < 32 by decide

theorem vt_ro [Kraken.Labels] {t : Nat} (ht : t < 6) : (addrOf (tabVt t).vtable, 32) ∈ colRo := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

/-- The kind of table `t`, with its number of columns. -/
theorem tab_kind : ∀ t < 6, ∃ kind, (tabVt t, kind) ∈ ProverAsm.Contract.Layout.tableKinds ∧ kind.nCommittedColumns = widthOf t := by
  have w : (List.range 6).map widthOf = [15, 15, 8, 15, 14, 137] := by decide +kernel
  have w : ∀ t (h : t < 6), widthOf t = [15, 15, 8, 15, 14, 137][t] := fun t h ↦ by
    have := congrArg (·[t]?) w
    rw [List.getElem?_map, List.getElem?_range h, List.getElem?_eq_getElem (by exact h)] at this
    exact Option.some.inj this
  intro t ht
  rw [w t ht]
  match t, ht with
  | 0, _ => exact ⟨.arith true, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩
  | 1, _ => exact ⟨.arith false, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩
  | 2, _ => exact ⟨.set, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩
  | 3, _ => exact ⟨.deref, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩
  | 4, _ => exact ⟨.jump, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩
  | 5, _ => exact ⟨.keccak, by simp [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, tabVt], rfl⟩

theorem numRet : ∀ t < 6, BusTables.limOk 0 (eNum t) = true ∧ BusTables.limOk 0 (eFirstCol t) = true := by decide

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {ws P P' : List (BitVec 64 × Nat)} {k i j t n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {d0 : DataMem} {tt cb To Ti q : BitVec 64} {cap : Nat} {bus cs : List ColumnClaim} {ev : List (List E × List E)}

/-- **The run is at the head of the loop over the tables**, or before it. -/
structure TabAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState) (d0 : DataMem)
    (ws : List (BitVec 64 × Nat)) (cb : BitVec 64) (cap : Nat) (tt : BitVec 64) (j : Nat) (P : List (BitVec 64 × Nat)) (cs : List ColumnClaim) (σ' : RtState) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 colL d0 j (P ++ (cb, 56 * cap) :: ws) ws σ' st
  claims : ClaimsIn (P ++ ws) st.data.dmem (fr m0 240) cb cap cs
  w80 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 80) 8 tt.toNat
  w120 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 120) 8 6

local notation "ColAt'" => ColAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 ws cb cap tt
local notation "TabAt'" => TabAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 ws cb cap tt

theorem claims_same {d d' : DataMem} (h : ClaimsIn (P ++ ws) d (fr m0 240) cb cap cs) (hb : OwnSame (P ++ (cb, 56 * cap) :: ws) d d') {L : List (Nat × Nat)} (hf : FrSame m0 L d d') (hc : clear L 240 24 = true) : ClaimsIn (P ++ ws) d' (fr m0 240) cb cap cs := by
  refine h.keep (fun _ h ↦ h) (hb.sub fun _ hx ↦ ws_own hx) (fun i hi ↦ ?_) fun i hi ↦ hf.byte hc (by decide) hi
  have := h.le
  exact hb _ (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by simp only; omega))

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k)
include H hpl

/-- **A table's columns**, from column `i`. -/
theorem col_loop (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (ht : t < 6) (X : TabIn ws d0 tt ev) (hcap : bus.length + 141 < cap) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' P', ColAt' t 5877 P' (colsAt bus ev (t + 1) 0) σ'' st' → Eventually (step1 Host.exe) R st') :
    ∀ n i, i + n + 1 = widthOf t → ∀ P σ' st, ColAt' t 5927 P (colsAt bus ev t i) σ' st → ColRegs tt t i st.data → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro i hi P σ' st h r
    have tn := table_nums t ht
    refine col_step H hpl U ht (by omega) X h r (Nat.lt_of_le_of_lt (colsAt_length X.width ht) hcap) stop fun s1 σ1 P1 h1 r1 ↦ ?_
    rw [← colsAt_succ (by rw [X.width t ht]; omega)] at h1
    refine go H hpl h1.here.kept okNextCol [0, 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), tt + BitVec.ofNat 64 (48 * t)] 0 rfl rfl h1.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h1.here.reach
      ⟨r1.r12, r1.rbx, r1.rbp, r1.r14, r1.r15, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, fun s2 G2 K2 ↦ ?_, trivial⟩
    · refine cont s2 σ1 P1 ?_
      rw [← colsAt_next (i := i + 1) (by rw [X.width t ht]; omega)]
      exact h1.leaf H hpl G2 K2 rfl rfl rfl
    · have := (isE_nat (x := widthOf t) (y := i + 1) G2.conds.1 rfl (ad_nat rfl rfl) (by omega) (by omega)).not.mp (by decide)
      omega
  | succ n ih =>
    intro i hi P σ' st h r
    have tn := table_nums t ht
    refine col_step H hpl U ht (by omega) X h r (Nat.lt_of_le_of_lt (colsAt_length X.width ht) hcap) stop fun s1 σ1 P1 h1 r1 ↦ ?_
    rw [← colsAt_succ (by rw [X.width t ht]; omega)] at h1
    refine go H hpl h1.here.kept okNextCol [0, 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), tt + BitVec.ofNat 64 (48 * t)] 0 rfl rfl h1.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h1.here.reach
      ⟨r1.r12, r1.rbx, r1.rbp, r1.r14, r1.r15, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, fun s2 G2 K2 ↦ ?_, trivial⟩
    · have := (isE_nat (x := widthOf t) (y := i + 1) G2.conds.1 rfl (ad_nat rfl rfl) (by omega) (by omega)).mp rfl
      omega
    · obtain ⟨a1, a2, a3, a4, a5, -⟩ := G2.regs
      refine ih (i + 1) (by omega) P1 σ1 s2 (h1.leaf H hpl G2 K2 rfl rfl rfl) ⟨a1, a2, a3.trans (ad_nat rfl rfl), a4.trans ((ad_nat rfl rfl).trans ?_), a5⟩
      rw [Nat.mul_succ, Nat.add_comm]

/-- **A table**: 5884 to 5877. -/
theorem one_table (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (V : ColUse rt S Sr σ T pool wp tb cell sc blocks m0) (ht : t < 6) (X : TabIn ws d0 tt ev) (hcap : bus.length + 141 < cap) (stop : ∀ st', Refused k s0 st' → R st')
    (h : TabAt' 5884 P (colsAt bus ev t 0) σ' st) (tabs : ∀ i < 12, ProverAsm.Runtime.WordAt st.data.dmem (fr m0 (480 + 8 * i)) 8 (tabWord i).toNat) (r1 : reg st.data .rax = BitVec.ofNat 64 t) (r2 : reg st.data .rcx = BitVec.ofNat 64 (16 * t))
    (cont : ∀ st' σ'' P', ColAt' t 5877 P' (colsAt bus ev (t + 1) 0) σ'' st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  have tn := table_nums t ht
  have seen : ∀ {r : BitVec 64 × Nat}, r ∈ colRo → ∀ {m : MachineData} {σ1 : RtState} {own : List (BitVec 64 × Nat)}, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ1 lines' own m → Seen S m0 m.dmem r := fun {r} hr {m σ1 own} K ↦ by
    have now := fun q (hq : InRange r.1 r.2 q) ↦ V.ro.now H K (q := q) ⟨_, hr, hq⟩
    exact ⟨colRo_pos r hr, (V.ro.off _ hr).1, fun i hi ↦ (now _ (inRange_lt' hi)).2.1, fun q hq ↦ (now q hq).2.2.2.2.2⟩
  have word : ∀ {r : BitVec 64 × Nat}, r ∈ colRo → ∀ {m : MachineData} {σ1 : RtState} {own : List (BitVec 64 × Nat)}, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ1 lines' own m → ∀ {o v : Nat}, o + 8 ≤ r.2 →
      ProverAsm.Runtime.WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt m.dmem (r.1 + BitVec.ofNat 64 o) 8 v := fun {r} hr {m σ1 own} K {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (V.ro.now H K ⟨_, hr, inRange_lt' (by omega)⟩).1
  have tw : ∀ {v : Nat}, v < 2 ^ 32 → (BitVec.ofNat 64 v).toNat = v := fun hv ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the number of columns
  have e1 : tabWord (2 * t) = symVal (tabData t) := by unfold tabWord; rw [ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide)]
  have e2 : tabWord (2 * t + 1) = symVal (.label (tabVt t).vtable) := by unfold tabWord; rw [ite_eq_right (by omega), show (2 * t + 1) / 2 = t by omega]
  have g1 := tabs (2 * t) (by omega)
  have g2 := tabs (2 * t + 1) (by omega)
  rw [e1, show 480 + 8 * (2 * t) = 480 + 16 * t by omega] at g1
  rw [e2, show 480 + 8 * (2 * t + 1) = 488 + 16 * t by omega] at g2
  have sv : ∀ {E : Env} {x : Sym}, (∃ l, x = .label l) ∨ (∃ n, x = .lit n) → symVal x = x.eval E := fun h ↦ by
    rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩ <;> rfl
  have td : (∃ l, tabData t = .label l) ∨ ∃ n, tabData t = .lit n := by
    match t with
    | 0 => exact .inl ⟨_, rfl⟩
    | 1 => exact .inl ⟨_, rfl⟩
    | t + 2 => exact .inr ⟨_, rfl⟩
  refine go H hpl K (okNum t ht) [addrOf (tabVt t).vtable] 0 (numRet t ht).1 rfl h.here.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact seen (vt_ro ht) K) (List.pairwise_singleton _ _) (.inl rfl) h.here.reach ⟨r1, r2, trivial⟩
    ⟨?_, ?_, word (vt_ro ht) K (o := 24) (show 24 + 8 ≤ 32 by decide) (V.slots t ht), trivial⟩ ?_ ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  · show ProverAsm.Runtime.WordAt _ (fr m0 (480 + 16 * t + 8 - 8)) 8 _
    rw [Nat.add_sub_cancel, ← sv td]
    exact g1
  · show ProverAsm.Runtime.WordAt _ (fr m0 (488 + 16 * t + 8 - 8)) 8 _
    rw [Nat.add_sub_cancel]
    exact g2
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
    exact ⟨.inr (by omega), .inr (by omega), .inl rfl⟩
  obtain ⟨kind, hk, hn⟩ := tab_kind t ht
  have f1 : FrSame m0 [(104, 112), (160, 168)] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  have o1 : OwnSame (P ++ (cb, 56 * cap) :: ws) st.data.dmem s1.data.dmem := Got.held H K G1 rfl
  refine pure_step H (L := []) (V := fun _ ↦ False) (X := fun _ ↦ False) (Sr := Sr) (kp := P ++ (cb, 56 * cap) :: ws) (V.count _ _ hk Sr) U.deep K1 G1.pc.1 (fun hp _ ↦ hp.1) G1.reach (fun _ h ↦ h) (fun m' ⟨a1, _, a3, a4⟩ ↦ ⟨a1, fun q hq ↦ a3 q fun hx ↦ hq (.inl hx), a4.trans K1.df⟩)
    (fun _ hx ↦ hx.elim) fun s2 ⟨_, hax, _, _⟩ K2 A2 _ ↦ ?_
  rw [hn] at hax
  have hax : reg s2.data .rax = BitVec.ofNat 64 (widthOf t) := BitVec.eq_of_toNat_eq (by rw [hax, tw (by omega)])
  have f2 : FrSame m0 [(104, 112), (160, 168)] st.data.dmem s2.data.dmem := frSame_add f1 A2.frame rfl
  have o2 := o1.trans A2.blocks
  obtain ⟨z1, z2, -⟩ : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 104) 8 (BitVec.ofNat 64 (16 * t)).toNat ∧ ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 160) 8 (BitVec.ofNat 64 t).toNat ∧ True := G1.words
  rw [tw (by omega)] at z1 z2
  have z1 := A2.frame.word rfl (by decide) z1
  have z2 := A2.frame.word rfl (by decide) z2
  -- the first column
  refine go H hpl K2 (okFirstCol t ht) [addrOf basesL, 0, BitVec.ofNat 64 (widthOf t), tt, BitVec.ofNat 64 (baseOf t)] 0 (numRet t ht).2 rfl (A2.pc.trans G1.pc.2) (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact seen List.mem_cons_self K2) (List.pairwise_singleton _ _) (.inl rfl) A2.reach
    ⟨hax, trivial⟩ ⟨?_, f2.word rfl (by decide) h.w120, f2.word rfl (by decide) h.w80, ?_, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 t).toNat
    rw [tw (by omega)]
    exact z2
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 (baseOf t)).toNat
    rw [tw (by omega)]
    exact word List.mem_cons_self K2 (o := 8 * t) (by show 8 * t + 8 ≤ 48; omega) (V.bases t ht)
  · have : BitVec.ofNat 64 (widthOf t) = 0 := (isZ_iff G3.conds.1).mp rfl
    have := congrArg BitVec.toNat this
    rw [tw (by omega)] at this
    exact absurd this (by show ¬ widthOf t = 0; omega)
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := G3.regs
  have f3 : FrSame m0 [(104, 120), (160, 168)] st.data.dmem s3.data.dmem := frSame_add (f2.mono rfl) (FrSame.mono (L' := [(112, 120)]) G3.frame rfl) rfl
  have f23 : FrSame m0 [(112, 120)] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have o3 := o2.trans (Got.held H K2 G3 rfl)
  have w112 : ProverAsm.Runtime.WordAt s3.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 (baseOf t)).toNat := G3.words.1
  rw [tw (by omega)] at w112
  have h3 : ColAt' t 5927 P (colsAt bus ev t 0) σ' s3 := ⟨⟨G3.pc, K3, frSame_add h.here.frame f3 rfl, h.here.same.trans (o3.sub fun _ hx ↦ ws_own (List.mem_append_right _ hx)), G3.reach⟩, claims_same h.claims o3 f3 rfl,
    ⟨f3.word rfl (by decide) h.w80, f23.word rfl (by decide) z1, w112, f3.word rfl (by decide) h.w120, f23.word rfl (by decide) z2, fun i hi ↦ f3.word (by simp [clear]; omega) (by omega) (tabs i hi)⟩⟩
  refine col_loop H hpl U ht X hcap stop cont (widthOf t - 1) 0 (by omega) P σ' s3 h3 ⟨a1, a3, a5, a4, a2.trans ?_⟩
  by_cases h0 : t = 0
  · subst h0
    exact (BitVec.add_zero tt).symm
  · rw [show tabAt t = ad (.var 21) (.lit (48 * t)) from ite_eq_right h0]
    exact ad_eval _ _ _

/-- **The six tables**, from table `t`. -/
theorem tab_loop (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (V : ColUse rt S Sr σ T pool wp tb cell sc blocks m0) (X : TabIn ws d0 tt ev) (hcap : bus.length + 141 < cap) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' P', ColAt' 5 5976 P' (colsAt bus ev 6 0) σ'' st' → Eventually (step1 Host.exe) R st') :
    ∀ n t, t + n = 5 → ∀ P σ' st, TabAt' 5884 P (colsAt bus ev t 0) σ' st → (∀ i < 12, ProverAsm.Runtime.WordAt st.data.dmem (fr m0 (480 + 8 * i)) 8 (tabWord i).toNat) → reg st.data .rax = BitVec.ofNat 64 t → reg st.data .rcx = BitVec.ofNat 64 (16 * t) → Eventually (step1 Host.exe) R st := by
  have next : ∀ t < 6, ∀ {P σ' st}, ColAt' t 5877 P (colsAt bus ev (t + 1) 0) σ' st → (∀ st', ColAt' t (if t = 5 then 5976 else 5884) P (colsAt bus ev (t + 1) 0) σ' st' → reg st'.data .rax = BitVec.ofNat 64 (t + 1) → reg st'.data .rcx = BitVec.ofNat 64 (16 * (t + 1)) → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := fun t ht {P σ' st} h c ↦ by
    have tw : ∀ {v : Nat}, v < 2 ^ 32 → (BitVec.ofNat 64 v).toNat = v := fun hv ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine go H hpl h.here.kept (okNextTab t ht) [] 0 rfl rfl h.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h.here.reach trivial
      ⟨by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [tw (by omega)]; exact h.words.w104, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [tw (by omega)]; exact h.words.w160, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
    exact c s1 (h.leaf H hpl G1 K1 rfl rfl rfl) G1.regs.1 G1.regs.2.1
  intro n
  induction n with
  | zero =>
    intro t ht P σ' st h tabs r1 r2
    obtain rfl : t = 5 := ht
    exact one_table H hpl U V (by decide) X hcap stop h tabs r1 r2 fun s1 σ1 P1 h1 ↦ next 5 (by decide) h1 fun s2 h2 _ _ ↦ cont s2 σ1 P1 h2
  | succ n ih =>
    intro t ht P σ' st h tabs r1 r2
    refine one_table H hpl U V (by omega) X hcap stop h tabs r1 r2 fun s1 σ1 P1 h1 ↦ next t (by omega) h1 fun s2 h2 c1 c2 ↦ ?_
    rw [ite_eq_right (by omega)] at h2
    exact ih (t + 1) (by omega) P1 σ1 s2 ⟨h2.here, h2.claims, h2.words.w80, h2.words.w120⟩ h2.words.tabs c1 c2

end

#guard_axioms tab_loop

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
