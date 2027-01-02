module

public import ProverAsm.Whir.Rec.Commit.Steps
import all ProverAsm.Whir.Rec.Commit.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the tree's builder

From the return of `standard` (2500) to the return of `MerkleBuilder::new` (2520).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement (TablesAt tableRegions)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The tables of Keccak's permutation. -/
abbrev kecTables := ProverAsm.Statement.Keccak.keccakFTables

/-- The ghosts at directive 2500. -/
def gN (m0 : MachineData) (mu rate : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 18 => BitVec.ofNat 64 4
  | 19 => BitVec.ofNat 64 (mu - 4)
  | 20 => BitVec.ofNat 64 (2 ^ mu)
  | 21 => BitVec.ofNat 64 rate
  | _ => 0

/-- The ranges that the walk to `new` writes. -/
def limN : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 48, 56), (0, 3144, 3152), (0, 232, 240), (0, 1176, 1184)]

/-- The ranges from 2500 to 2520. -/
def frsN : List (Nat × Nat) := [] ++ frOf limN ++ ([] ++ [(1168, 1496)])

/-- The blocks of the builder that are not empty. -/
def builderBlocks (p np up : BitVec 64) (ups : List (BitVec 64)) (st : Builder) : List (BitVec 64 × Nat) := (builderRegions p np up ups none st).tail.filter fun r ↦ 0 < r.2

end

public section

theorem kec_tables : ∀ t ∈ kecTables, t ∈ recTables ++ calleeTables := by heavy_decide

theorem kec_pos : ∀ t ∈ kecTables, 0 < t.2.length := by heavy_decide

theorem new_callee : newLabel ∈ recCallees := callee_mem 2519 (by decide +kernel) (by decide +kernel)

/-- The regions and one read-only table, as regions. -/
theorem regions_one [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {rs : List (BitVec 64 × Nat)} {t : BitVec 64 × Nat} (h : RegionsRo σ m S rs [t]) : Regions σ m S (rs ++ [t]) :=
  ⟨fun r hr ↦ (List.mem_append.mp hr).elim (h.1.1 r) (h.2.1 r), List.pairwise_append.mpr ⟨h.1.2, List.pairwise_singleton _ _, fun r hr t' ht ↦ (h.2.2 t' ht r hr).symm⟩⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {mu rate lanes : Nat}

/-- **The code from 2500 makes the builder** of `2^(mu - 4 + rate)` leaves of 48 words. -/
theorem new_call (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0)
    (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (R0 : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 readOnly) (hp : Placed recCode k)
    (hspec : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2500)) (hr : Reaches s0 st)
    (h4 : 4 ≤ mu) (h30 : mu ≤ 30) (h24 : rate ≤ 24) (rbx : (reg st.data .rbx).toNat = 4) (r14 : (reg st.data .r14).toNat = mu - 4) (r15 : (reg st.data .r15).toNat = 2 ^ mu) (r13 : reg st.data .r13 = 1)
    (w16 : FrWord m0 16 rate st.data) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' np up ups, let B := Builder.new (2 ^ (mu - 4 + rate)) 48 48 48 lanes
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' (builderBlocks (fr m0 1168) np up ups B ++ own) frsN st'.data →
      st'.pc = Host.addrOf (k + 2520) → BuilderAt st'.data.dmem (fr m0 1168) lanes B np up ups none → (builderRegions (fr m0 1168) np up ups none B).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) →
      (∀ u ∈ ups, u.toNat % 8 = 0) → (reg st'.data .rbx).toNat = 4 → (reg st'.data .r14).toNat = rate → (reg st'.data .r15) = fr m0 1168 → (reg st'.data .r13).toNat = 48 →
      FrWord m0 224 16 st'.data → FrWord m0 3136 (2 ^ mu) st'.data → FrWord m0 40 (2 ^ (mu - 4 + rate)) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  have hA : Reads atN recFrame 8 S m0 st.data.dmem (gN m0 mu rate) [] := reads0 rfl rfl
  have hpw : 2 ^ mu < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hsum : 2 ^ (mu - 4) * 2 ^ rate = 2 ^ (mu - 4 + rate) := (Nat.pow_add _ _ _).symm
  have hsz : 16 * 2 ^ (mu - 4) = 2 ^ mu := by
    rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have hN : 2 ^ (mu - 4 + rate) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have s1 : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 4) = BitVec.ofNat 64 16 := shl_nat 1 (by decide)
  have s2 : BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 (mu - 4)) = BitVec.ofNat 64 (2 ^ mu) := by rw [s1, shl_nat 16 (by omega), hsz]
  have s3 : BinOp.apply .shl .W64 (BitVec.ofNat 64 3) (BitVec.ofNat 64 4) = BitVec.ofNat 64 48 := shl_nat 3 (by decide)
  have s4 : BinOp.apply .and .W32 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 63) = BitVec.ofNat 64 rate := and63_nat rate (by omega)
  have s5 : BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (mu - 4))) (BinOp.apply .and .W32 (BitVec.ofNat 64 rate) (BitVec.ofNat 64 63)) = BitVec.ofNat 64 (2 ^ (mu - 4 + rate)) := by
    rw [s4, shl_nat 1 (by omega), shl_nat _ (by omega), Nat.one_mul, hsum]
  refine ro_walk H hAr hA hk hS hp wN hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro p hp'
    simp only [atN, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact reg_nat rbx
    · exact reg_nat r14
    · exact reg_nat r15
    · exact r13
  · intro w hw h0
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, by decide, word_nat w16⟩
  · intro w hw h0
    obtain rfl := List.mem_singleton.mp hw
    exact absurd rfl h0
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, rfl, trivial⟩
  refine ⟨fun _ h _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · exfalso
    have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 ^ mu)) (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 (mu - 4)))) = true := h.2.1.1
    rw [s2, ProverAsm.Commit.X64.Keep.eq_nat hpw hpw] at h
    simp at h
  have hpc1 : st1.pc = Kraken.label! newLabel ∧ retOf st1.data = Host.addrOf (k + 2520) := hl.2.2
  have hM1 := (Mid.start hk).leaf H hAr hS hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limN) (by decide +kernel) (by decide)
  have frw : ∀ {o : Nat} {v : Sym} {n : Nat}, hasWord atN wN.S1 0 (o + 8) v = true → v.eval (atN.envAt k (gN m0 mu rate) st.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → FrWord m0 o n st1.data := fun h h1 h2 ↦ by
    have := ro_fr hA hl h
    rwa [h1, nat64 h2] at this
  have rg : ∀ r {v : Sym}, wN.S1.reg r = some v → reg st1.data r = v.eval (atN.envAt k (gN m0 mu rate) st.data) := fun r v h ↦ hl.1.regs r v h
  have f224 := frw (o := 224) (v := .bin .shl .W64 (.lit 1) (.var 18)) (by decide +kernel) s1 (by decide)
  have f3136 := frw (o := 3136) (v := .bin .shl .W64 (.bin .shl .W64 (.lit 1) (.var 18)) (.var 19)) (by decide +kernel) s2 hpw
  have f40 := frw (o := 40) (v := .bin .shl .W64 (.bin .shl .W64 (.lit 1) (.var 19)) (.bin .and .W32 (.var 21) (.lit 63))) (by decide +kernel) s5 hN
  have g1 : reg st1.data .rdi = fr m0 1168 := (rg .rdi (v := .ptr 0 1176) rfl).trans (hA.eval_ptr (k := k) 1168)
  have g2 : reg st1.data .rsi = BitVec.ofNat 64 (2 ^ (mu - 4 + rate)) := (rg .rsi rfl).trans s5
  have g3 : reg st1.data .rdx = BitVec.ofNat 64 48 := (rg .rdx rfl).trans s3
  have g4 : reg st1.data .rcx = BitVec.ofNat 64 48 := (rg .rcx rfl).trans s3
  have g5 : reg st1.data .r8 = BitVec.ofNat 64 48 := (rg .r8 rfl).trans s3
  have g6 : reg st1.data .r13 = BitVec.ofNat 64 48 := (rg .r13 rfl).trans s3
  have g7 : reg st1.data .r14 = BitVec.ofNat 64 rate := (rg .r14 rfl).trans s4
  have g8 : reg st1.data .r15 = fr m0 1168 := (rg .r15 (v := .ptr 0 1176) rfl).trans (hA.eval_ptr (k := k) 1168)
  have g9 : reg st1.data .rbx = BitVec.ofNat 64 4 := rg .rbx rfl
  have hk1 := hM1.kept
  obtain ⟨f1, f2, f3⟩ := frame_lent H hk1 hSr (o := 1168) (n := 328) (by decide)
  have R := R0.sub (ts' := tableRegions kecTables) fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, kec_tables t ht, rfl⟩))
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  have hlent : Lent S Sr a.ps own m0 st1.data [(reg st1.data .rdi, builderBytes)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    rw [g1]
    exact ⟨f1, f3⟩
  have h0 : ∀ r ∈ [(reg st1.data .rdi, builderBytes)], ¬ r.2 = 0 := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    show ¬ (328 : Nat) = 0
    decide
  have hpre : NewPre rt Sr σ' (2 ^ (mu - 4 + rate)) 48 48 48 st1.data := by
    refine ⟨hk1.rtPre H (by omega) hSr, hk1.df, (hk1.rule H (by decide) (by omega)).1, by rw [g1]; exact f2, R.tablesAt H hk1 (by omega) hSr fun t ht ↦ htab t (kec_tables t ht), ?_,
      by rw [g2, nat64 hN], by rw [g3]; rfl, by rw [g4]; rfl, by rw [g5]; rfl, by decide, by decide, by decide⟩
    refine regions_one (rs := [(reg st1.data .rdi, builderBytes)]) (hlent.regionsRo H hk1 h48 (by omega) hSr (fun r hr h ↦ absurd h (h0 r hr)) (List.pairwise_singleton _ _) R (fun t ht ↦ ?_) fun r hr h ↦ absurd h (h0 r hr))
    obtain rfl := List.mem_singleton.mp ht
    exact kec_pos _ List.mem_cons_self
  refine call_step (hspec σ' _ _ _ _) hpc1.1 hpre hr1 (fun st' hpc' hsp' hq hr' ↦ ?_) fun st' hr' ha ↦ stop st' (rec_sub new_callee hr1 hpc1.1 hr' ha)
  obtain ⟨σ'', np, up, ups, hpost, hng, hkl, hfresh, hdf, hB, htail, hap, -, hal⟩ := hq
  rw [g1] at hpost hB htail hap
  have hsv : ∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r := hpost.1.1
  have hM2 := (Mid.start hk1).alloc H hAr hSr (o := 1168) (n := 328) (by decide) (fun q hq ↦ hq) hpost hng hsp' hdf hkl hfresh
    (bs := builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (mu - 4 + rate)) 48 48 48 lanes)) ?_ ?_
  · refine cont st' σ'' np up ups (hM1.trans hM2) (hpc'.trans hpc1.2) hB hap hal ?_ ?_ ((hsv _ rfl).trans g8) ?_ (hM2.word f224 (by decide) (by decide)) (hM2.word f3136 (by decide) (by decide))
      (hM2.word f40 (by decide) (by decide)) hr'
    · rw [hsv _ rfl, g9]; rfl
    · rw [hsv _ rfl, g7, nat64 (by omega)]
    · rw [hsv _ rfl, g6]; rfl
  · unfold builderBlocks
    refine List.Pairwise.imp_of_mem (fun {r r'} hr _ ha he ↦ ?_) ((List.Pairwise.sublist (List.tail_sublist _) hap).filter _)
    subst he
    have := of_decide_eq_true (List.mem_filter.mp hr).2
    unfold Apart at ha
    omega
  · intro b hb
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact (htail b h1 (of_decide_eq_true h2)).2

end

end

end ProverAsm.Whir.Rec.Commit
