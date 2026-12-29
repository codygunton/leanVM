module

public import ProverAsm.Witness.X64.Linear.CLoop

/-!
# The stores on the machine

Lane `L`'s head (directive `178`, `HInv`): `RHO[L]` and `PI[L]` from the tables (`fh_ok`), to the
store loop's head (`191`, `SInv`, `head_step`). The store of position `n = 64 L + z` (`wF`, from the
template `fT`): `out`'s position `dstp n` the XOR of `a`'s position `n` and `d`'s
`64 (L % 5) + z`; back to `191`, to the next lane's head, or out to the return (`212`) after the last
(`store_step`, `store_spec`).
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps keeps_get)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes load_of_wordBytes eval_cmp_eq eval_add_lit
  eval_lit_add)
open ProverAsm.Statement.Keccak (positionsBytes linearStack linearTables rhoBytes piBytes)
open ProverAsm.Statement (stackOf TableAt)
open LeanVM.Parameters (keccakRho keccakPi)
open ProverAsm.Model.KeccakGkr.Witness (keccakPi_lt keccakRho_lt rhoPiSrc rhoPiSrc_dst)

@[expose] public section

section
variable [Kraken.Labels]

/-- `RHO`'s address. -/
def rhoA : BitVec 64 := (Kraken.label! rhoLabel).toBitVec

/-- `PI`'s address. -/
def piA : BitVec 64 := (Kraken.label! piLabel).toBitVec

/-- A lane head's environment: region 0 `RHO`, region 1 `PI`. -/
def hEnv (L : Nat) (d : MachineData) : Env := (fhT L).env d [(rhoA, 100), (piA, 200)] fun _ ↦ 0

/-- **At the store of position `n = 64 L + z`** (directive `191`): RBX `RHO[L] + z`, R14
`64 PI[L]`, RDI `a + 32 + 4096 L`, R11 `F + 20512 + 4096 (L % 5)`, R15 `64 z`, RDX `L + 1`, RCX
`F + 20512 + 4096 L`, R8, R9, R10 as at the lane head; `d`'s words, the first `n` stores. -/
structure SInv (m0 : MachineData) (n : Nat) (d : MachineData) : Prop where
  base : Base m0 d
  rbx : reg d .rbx = BitVec.ofNat 64 (keccakRho.getD (n / 64) 0 + n % 64)
  r14 : reg d .r14 = BitVec.ofNat 64 (64 * keccakPi (n / 64))
  rdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 + 4096 * (n / 64))
  r11 : reg d .r11 = frameOf m0 + BitVec.ofNat 64 (20512 + 4096 * (n / 64 % 5))
  r15 : reg d .r15 = BitVec.ofNat 64 (64 * (n % 64))
  rdx : reg d .rdx = BitVec.ofNat 64 (n / 64 + 1)
  rcx : reg d .rcx = frameOf m0 + BitVec.ofNat 64 (20512 + 4096 * (n / 64))
  r8 : reg d .r8 = BitVec.ofNat 64 magic
  r9 : reg d .r9 = rhoA
  r10 : reg d .r10 = piA
  dd : FrameW d.dmem (frameOf m0) 20480 2560 (Dw (bOf m0))
  out : OutDone m0 n d

/-- A store's regions: `a`'s position `n`, `d`'s position `64 (L % 5) + z`, `out`'s `dstp n`. -/
def sRegions (m0 : MachineData) (n : Nat) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi + BitVec.ofNat 64 (64 * n), 64),
    (frameOf m0 + BitVec.ofNat 64 (20480 + 64 * (64 * (n / 64 % 5) + n % 64)), 64),
    (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n), 64)]

/-- A store's ghosts: RBX, R14, RSI, RDI, R11, R15, RDX, RCX. -/
def sVars (d : MachineData) (j : Nat) : BitVec 64 :=
  if j = 40 then reg d .rbx else if j = 41 then reg d .r14 else if j = 42 then reg d .rsi
  else if j = 43 then reg d .rdi else if j = 44 then reg d .r11 else if j = 45 then reg d .r15
  else if j = 46 then reg d .rdx else reg d .rcx

/-- A store's environment. -/
def sEnv (m0 : MachineData) (n : Nat) (d : MachineData) : Env := fT.env d (sRegions m0 n) (sVars d)

end

end

public section

/-! ## The tables -/

section
variable [Kraken.Labels] {m0 : MachineData}

omit [Kraken.Labels] in
theorem mem_linearTables_pi : (piLabel, piBytes) ∈ linearTables := List.mem_cons_self

omit [Kraken.Labels] in
theorem mem_linearTables_rho : (rhoLabel, rhoBytes) ∈ linearTables :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- A table's bytes stay: tables are apart from `out` and the stack. -/
theorem table_keep (hpre : Pre m0) {d : MachineData} (hB : Base m0 d) {t : Label × List UInt8}
    (ht : t ∈ linearTables) {i : Nat} (hi : i < t.2.length) :
    d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) = some t.2[i] := by
  obtain ⟨-, -, htab, -, ⟨-, hno, -⟩, -, hapT⟩ := hpre.pre
  obtain ⟨⟨hby, -⟩, -, hnw, hapS⟩ := htab t ht
  have hF := hpre.top
  have hS : (stackOf m0 linearStack).toNat = (frameOf m0).toNat := rfl
  have hap := hapT t ht
  rw [hB.same _ fun hW ↦ ?_]
  · exact hby i hi
  · unfold W NoWrap Apart positionsBytes linearStack at *
    rcases hW with h | h
    · rw [inRange_iff hno, toNat_off hnw hi] at h
      omega
    · rw [inRange_iff (by omega), toNat_off hnw hi] at h
      omega

theorem rho_keep (hpre : Pre m0) {d : MachineData} (hB : Base m0 d) {i : Nat}
    (hi : i < rhoBytes.length) : d.dmem.get? (rhoA + BitVec.ofNat 64 i) = some rhoBytes[i] :=
  table_keep hpre hB mem_linearTables_rho hi

theorem pi_keep (hpre : Pre m0) {d : MachineData} (hB : Base m0 d) {i : Nat}
    (hi : i < piBytes.length) : d.dmem.get? (piA + BitVec.ofNat 64 i) = some piBytes[i] :=
  table_keep hpre hB mem_linearTables_pi hi

theorem table_nw (hpre : Pre m0) {t : Label × List UInt8} (ht : t ∈ linearTables) :
    NoWrap (Kraken.label! t.1).toBitVec t.2.length :=
  (hpre.pre.2.2.1 t ht).2.2.1

end

/-- `RHO` is read. -/
theorem rho_in [Kraken.Labels] {m0 : MachineData} : ∀ i < 100, LinRd m0 (rhoA + BitVec.ofNat 64 i) := fun i hi ↦
  .inr (.inl ⟨_, mem_linearTables_rho, by rw [rhoBytes_length]; exact ProverAsm.Runtime.inRange_ofNat hi (by decide)⟩)

/-- `PI` is read. -/
theorem pi_in [Kraken.Labels] {m0 : MachineData} : ∀ i < 200, LinRd m0 (piA + BitVec.ofNat 64 i) := fun i hi ↦
  .inr (.inl ⟨_, mem_linearTables_pi, by rw [piBytes_length]; exact ProverAsm.Runtime.inRange_ofNat hi (by decide)⟩)

/-! ## A lane's head -/

theorem fhOk_spec {L : Nat} (h : fhOk L = true) :
    ∃ S, run code (jumpTable code) [191] 178 (fhT L).S = some [⟨[], S, .at 191⟩] ∧ S.mem = [] ∧
      S.reg .rbx = some (.lit (keccakRho.getD L 0)) ∧ S.reg .r14 = some (.lit (64 * keccakPi L)) ∧
      S.reg .r11 = some (if L / 5 = 0 then .reg .rcx
        else .bin .sub .W64 (.reg .rcx) (.lit (20480 * (L / 5)))) ∧
      S.reg .r15 = some (.lit 0) ∧ S.reg .rdx = some (.lit (L + 1)) ∧
      Keeps S [.rcx, .rsi, .rdi, .rsp, .rbp, .r12, .r13] = true ∧
      ∀ r ∈ [Reg64.r8, .r9, .r10], S.reg r = (fhT L).S.reg r := by
  unfold fhOk at h
  split at h
  · rename_i S hw
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hb⟩, h14⟩, h11⟩, h15⟩, hd⟩, hk⟩, hr⟩ := h
    exact ⟨S, hw, hm, hb, h14, h11, h15, hd, hk, hr⟩
  · cases h

section
variable [Host] {k : Nat} {m0 : MachineData}

theorem head_wf (hpre : Pre m0) {L : Nat} {d : MachineData} (hB : Base m0 d) :
    (hEnv L d).WFRo := by
  have hr := table_nw hpre mem_linearTables_rho
  have hp := table_nw hpre mem_linearTables_pi
  rw [rhoBytes_length] at hr
  rw [piBytes_length] at hp
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro _ hb _ ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨fun i hi ↦ ?_, hr⟩
      show (d.dmem.get? (rhoA + BitVec.ofNat 64 i)).isSome
      rw [rho_keep hpre hB (by rw [rhoBytes_length]; exact hi)]
      rfl
    · refine ⟨fun i hi ↦ ?_, hp⟩
      show (d.dmem.get? (piA + BitVec.ofNat 64 i)).isSome
      rw [pi_keep hpre hB (by rw [piBytes_length]; exact hi)]
      rfl
  · have hlt := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_cons, List.length_nil] at hlt
    exact absurd (show r ∈ [0, 1] by simp; omega) hro

theorem head_match (hpre : Pre m0) {L : Nat} {d : MachineData} (h : HInv m0 L d) :
    Match (hEnv L d) (fhT L).S d := by
  refine Tpl.match_of (by simp [RegionsOk, fhT]) (fun p hp ↦ ?_) (by simp [fhT]) (by simp [fhT])
    (by simp [fhT]) (fun w hw i hi ↦ ?_) (by simp [fhT])
  · simp only [fhT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show reg d .r9 = rhoA + BitVec.ofInt 64 0
      rw [h.r9]; simp; rfl
    · show reg d .r10 = piA + BitVec.ofInt 64 0
      rw [h.r10]; simp; rfl
    · exact h.rdx
    · exact h.r8
  · simp only [fhT, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · show d.dmem.get? (rhoA + BitVec.ofNat 64 (4 * j + i)) = _
      have hi' : 4 * j + i < rhoBytes.length := by rw [rhoBytes_length]; simp at hi; omega
      rw [rho_keep hpre h.base hi']
      have := rho_bytes j hj i (by simpa using hi)
      rw [List.getElem?_eq_getElem hi'] at this
      exact this
    · show d.dmem.get? (piA + BitVec.ofNat 64 (8 * j + i)) = _
      have hi' : 8 * j + i < piBytes.length := by rw [piBytes_length]; simp at hi; omega
      rw [pi_keep hpre h.base hi']
      have := pi_bytes j hj i (by simpa using hi)
      rw [List.getElem?_eq_getElem hi'] at this
      exact this

omit [Host] in
/-- An address and an offset less a part of it. -/
theorem add_sub_ofNat (x : BitVec 64) (p q : Nat) :
    x + BitVec.ofNat 64 (p + q) - BitVec.ofNat 64 q = x + BitVec.ofNat 64 p := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- **A lane's head** (`178 → 191`): the store loop's first position of lane `L`. -/
theorem head_step (hp : Placed code k) (hpre : Pre m0) {L : Nat} (hL : L < 25) {d : MachineData}
    (h : HInv m0 L d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 191) ∧ SInv m0
        (64 * L) s.data)
      ⟨d, Host.addrOf (k + 178)⟩ := by
  obtain ⟨S, hw, hmem, hbx, h14, h11, h15, hdx, hk, hr⟩ := fhOk_spec (fh_ok L hL)
  have hwf := head_wf (L := L) hpre h.base
  refine ProverAsm.Runtime.walk_thenIn hp hw hwf (.of ⟨ProverAsm.Runtime.roIn (by simp [hEnv, fhT, Tpl.env]) rho_in,
    ProverAsm.Runtime.roIn (by simp [hEnv, fhT, Tpl.env]) pi_in, trivial⟩) ⟨trivial, trivial⟩ rfl (head_match hpre h)
    ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩, trivial⟩
  have hsame : SameOutside d.dmem s.data.dmem (fun _ ↦ False) :=
    (hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem])).mono
      fun p ⟨q, hq, _⟩ ↦ by cases hq
  have hkeep : ∀ r ∈ [Reg64.rcx, .rsi, .rdi, .rsp, .rbp, .r12, .r13], reg s.data r = reg d r :=
    fun r hr ↦ reg_of hm (keeps_get hk hr)
  have hB' : Base m0 s.data := base_of_within (lo := 0) (hi := 0) hpre h.base (by decide)
    (hsame.mono fun _ h ↦ h.elim) (hm.kept_ro hwf) hm.df
    ((hkeep .rsp (by simp)).trans h.base.rsp) fun r hr ↦ hkeep r (by
      simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl <;> simp)
  have hq : 64 * L / 64 = L := by omega
  have hm64 : 64 * L % 64 = 0 := by omega
  refine ⟨hB', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n hn w hw ↦ ?_⟩
  · rw [reg_of hm hbx, hq, hm64]; rfl
  · rw [reg_of hm h14, hq]; rfl
  · rw [hkeep .rdi (by simp), hq]; exact h.rdi
  · rw [reg_of hm h11, hq]
    split
    · rename_i h0
      show reg d .rcx = _
      rw [h.rcx, show L % 5 = L by omega]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d .rcx - _ = _
      rw [h.rcx, show 20512 + 4096 * L = 20512 + 4096 * (L % 5) + 20480 * (L / 5) by omega,
        add_sub_ofNat]
  · rw [reg_of hm h15, hm64]; rfl
  · rw [reg_of hm hdx, hq]; rfl
  · rw [hkeep .rcx (by simp), hq]; exact h.rcx
  · rw [reg_of hm ((hr .r8 (by simp)).trans rfl)]; rfl
  · rw [reg_of hm ((hr .r9 (by simp)).trans rfl)]
    show rhoA + BitVec.ofInt 64 0 = _
    simp
  · rw [reg_of hm ((hr .r10 (by simp)).trans rfl)]
    show piA + BitVec.ofInt 64 0 = _
    simp
  · exact h.dd.keep hsame fun _ _ _ _ h ↦ h
  · exact wordBytes_keep hsame (h.out n hn w hw) fun _ _ h ↦ h

/-! ## The stores -/

omit [Host] in
theorem dstp_lt {n : Nat} (hn : n < 1600) : dstp n < 1600 := by
  have := keccakPi_lt (n / 64) (by omega)
  unfold dstp
  omega

omit [Host] in
/-- `ρ` and `π` send the positions to distinct positions. -/
theorem dstp_inj {n n' : Nat} (hn : n < 1600) (hn' : n' < 1600) (h : dstp n = dstp n') : n = n' := by
  have e1 := rhoPiSrc_dst (l := n / 64) (z := n % 64) (by omega) (by omega)
  have e2 := rhoPiSrc_dst (l := n' / 64) (z := n' % 64) (by omega) (by omega)
  unfold dstp at h
  rw [h, e2] at e1
  omega

/-- `out`'s bytes are none of the stack's. -/
theorem out_not_stack (hpre : Pre m0) {o : Nat} (ho : o < 40992) :
    ¬ InRange (reg m0 .rsi) positionsBytes (frameOf m0 + BitVec.ofNat 64 o) := by
  obtain ⟨-, -, -, -, ⟨-, hno, hapS⟩, -⟩ := hpre.pre
  have hF := hpre.top
  have hS : (stackOf m0 linearStack).toNat = (frameOf m0).toNat := rfl
  unfold NoWrap Apart positionsBytes linearStack at *
  rw [inRange_iff hno, toNat_off hF ho]
  omega

theorem s_wf (hpre : Pre m0) {n : Nat} (hn : n < 1600) {d : MachineData} (h : SInv m0 n d) :
    (sEnv m0 n d).WFRo := by
  obtain ⟨-, -, -, ⟨hma, hna, hapA⟩, ⟨hmo, hno, hapO⟩, hap, -⟩ := hpre.pre
  have hF := hpre.top
  have hd := dstp_lt hn
  have hS : (stackOf m0 linearStack).toNat = (frameOf m0).toNat := rfl
  have hL : n / 64 % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold NoWrap Apart positionsBytes linearStack at *
  have e0 : (reg m0 .rdi + BitVec.ofNat 64 (64 * n)).toNat = (reg m0 .rdi).toNat + 64 * n :=
    toNat_off hna (by omega)
  have e1 : (frameOf m0 + BitVec.ofNat 64 (20480 + 64 * (64 * (n / 64 % 5) + n % 64))).toNat =
      (frameOf m0).toNat + (20480 + 64 * (64 * (n / 64 % 5) + n % 64)) := toNat_off hF (by omega)
  have e2 : (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n)).toNat = (reg m0 .rsi).toNat + 64 * dstp n :=
    toNat_off hno (by omega)
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n1 n2 hro hne hb hb' ↦ ?_)
  · simp only [sRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨fun i hi ↦ ?_,
        show (reg m0 .rdi + BitVec.ofNat 64 (64 * n)).toNat + 64 ≤ 2 ^ 64 by omega⟩
      rw [addr_add]
      exact h.base.kept _ (hma _ (by omega))
    · refine ⟨fun i hi ↦ ?_, show (frameOf m0 + BitVec.ofNat 64
          (20480 + 64 * (64 * (n / 64 % 5) + n % 64))).toNat + 64 ≤ 2 ^ 64 by omega⟩
      rw [addr_add]
      exact h.base.kept _ (hpre.map _ (by omega))
    · refine ⟨fun i hi ↦ ?_,
        show (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n)).toNat + 64 ≤ 2 ^ 64 by omega⟩
      rw [addr_add]
      exact h.base.kept _ (hmo _ (by omega))
  · have hr : r = 2 := by
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [sRegions, List.length_cons, List.length_nil] at hlt
      have h0 : r ≠ 0 := fun h0 ↦ hro (by subst h0; decide)
      have h1 : r ≠ 1 := fun h1 ↦ hro (by subst h1; decide)
      omega
    subst hr
    simp only [sRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | _ | r'
    · simp only [sRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · simp only [sRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · exact absurd rfl hne
    · simp [sRegions] at hb'

theorem s_match {n : Nat} (hn : n < 1600) {d : MachineData} (h : SInv m0 n d) :
    Match (sEnv m0 n d) fT.S d := by
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have hrho := keccakRho_lt (n / 64)
  have hpi := keccakPi_lt (n / 64) (by omega)
  refine Tpl.match_of (by simp [RegionsOk, sRegions, fT]) (fun p hp ↦ ?_) (by simp [fT])
    (by simp [fT]) (fun p hp ↦ ?_) (by simp [fT]) (by simp [fT])
  · simp only [fT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [fT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show reg d .rdi + reg d .r15 = reg m0 .rdi + BitVec.ofNat 64 (64 * n) + BitVec.ofInt 64 32
      rw [h.rdi, h.r15, BitVec.ofInt_ofNat]
      exact add_add_eq _ (by omega)
    · show reg d .r11 + reg d .r15 = frameOf m0 +
        BitVec.ofNat 64 (20480 + 64 * (64 * (n / 64 % 5) + n % 64)) + BitVec.ofInt 64 32
      rw [h.r11, h.r15, BitVec.ofInt_ofNat]
      exact add_add_eq _ (by omega)
    · show reg d .rsi + dstF (reg d .rbx) (reg d .r14) =
        reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n) + BitVec.ofInt 64 0
      rw [h.base.keep .rsi (by simp [keepRegs]), h.rbx, h.r14,
        dstF_eq _ (by omega) _ hpi, dstp, Nat.add_comm (n % 64)]
      simp

/-- `a`'s word `8 n + w` and `d`'s, as a store's loads read them. -/
theorem s_loads (hpre : Pre m0) {n : Nat} (hn : n < 1600) {d : MachineData} (h : SInv m0 n d)
    {w : Nat} (hw : w < 8) :
    (sEnv m0 n d).load 0 (8 * w) 8 = (bOf m0 (8 * n + w)).toBitVec ∧
      (sEnv m0 n d).load 1 (8 * w) 8 = (dw (bOf m0) (n / 64 % 5) (n % 64) w).toBitVec := by
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  refine ⟨load_of_wordBytes fun t ht ↦ ?_, load_of_wordBytes fun t ht ↦ ?_⟩
  · show d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (64 * n) + BitVec.ofNat 64 _) = _
    rw [add_add_eq _ (show 64 * n + (8 * w + t) = 8 * (8 * n + w) + t by omega)]
    exact awords_base hpre h.base _ (by omega) t ht
  · show d.dmem.get? (frameOf m0 + BitVec.ofNat 64 (20480 + 64 * (64 * (n / 64 % 5) + n % 64)) +
      BitVec.ofNat 64 _) = _
    have := h.dd (8 * (64 * (n / 64 % 5) + n % 64) + w) (by omega)
    rw [Dw_eq _ hz hw] at this
    rw [add_add_eq _ (show 20480 + 64 * (64 * (n / 64 % 5) + n % 64) + (8 * w + t) =
      20480 + 8 * (8 * (64 * (n / 64 % 5) + n % 64) + w) + t by omega)]
    exact this t ht

/-- **A store's leaf**: `Base`, `d`'s words, the first `n + 1` stores. -/
theorem s_leaf (hpre : Pre m0) {n : Nat} (hn : n < 1600) {d d' : MachineData} (h : SInv m0 n d)
    {S : SState} (hm : Match (sEnv m0 n d) S d') (hwo : WordsOk S 2 fSym = true)
    (hk : Keeps S [.rsp, .rbp, .r12, .r13, .r8, .r9, .r10] = true)
    (hrsi : S.reg .rsi = some (.var 42)) :
    Base m0 d' ∧ FrameW d'.dmem (frameOf m0) 20480 2560 (Dw (bOf m0)) ∧ OutDone m0 (n + 1) d' := by
  have hwf := s_wf hpre hn h
  obtain ⟨-, -, -, -, ⟨-, hno, hapS⟩, -⟩ := hpre.pre
  have hd := dstp_lt hn
  simp only [WordsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwo
  obtain ⟨hlim, hby⟩ := hwo
  have hb : (sEnv m0 n d).regions[2]? = some (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n), 64) := rfl
  unfold NoWrap positionsBytes at hno
  -- Writes only in `out`'s position `dstp n`.
  have hs : SameOutside d.dmem d'.dmem (InRange (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n)) 64) :=
    (hm.sameOutside_within hwf hlim).mono fun p ⟨q, hq, b, sz, hb', h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb'
      simp only at h1 h2
      rw [inRange_iff (by rw [toNat_off hno (by omega)]; omega)]
      omega
  have e2 : (reg m0 .rsi + BitVec.ofNat 64 (64 * dstp n)).toNat = (reg m0 .rsi).toNat + 64 * dstp n :=
    toNat_off hno (by omega)
  have hsO : SameOutside d.dmem d'.dmem (InRange (reg m0 .rsi) positionsBytes) :=
    hs.mono fun p hp ↦ by
      rw [inRange_iff (by omega), e2] at hp
      unfold positionsBytes
      rw [inRange_iff hno]
      omega
  have hkeep : ∀ r ∈ [Reg64.rsp, .rbp, .r12, .r13, .r8, .r9, .r10], reg d' r = reg d r :=
    fun r hr ↦ reg_of hm (keeps_get hk hr)
  have hst : ∀ o, o < 40992 → ∀ t < 8, o + 8 ≤ 40992 →
      ¬ InRange (reg m0 .rsi) positionsBytes (frameOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t) :=
    fun o _ t ht ho ↦ by rw [addr_add]; exact out_not_stack hpre (by omega)
  refine ⟨⟨(hkeep .rsp (by simp)).trans h.base.rsp, fun r hr ↦ ?_,
      (h.base.same.trans hsO).mono fun p hp ↦ hp.elim id .inl, fun p hp ↦ hm.kept_ro hwf p (h.base.kept p hp),
      hm.df.trans h.base.df, wordBytes_keep hsO h.base.rbx (hst _ (by decide) · · (by decide)),
      wordBytes_keep hsO h.base.r14 (hst _ (by decide) · · (by decide)),
      wordBytes_keep hsO h.base.r15 (hst _ (by decide) · · (by decide))⟩,
    h.dd.keep hsO fun k hk t ht ↦ hst _ (by omega) t ht (by omega), fun n' hn' w hw ↦ ?_⟩
  · simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hkeep .rbp (by simp)).trans (h.base.keep .rbp (by simp [keepRegs]))
    · exact (hkeep .r12 (by simp)).trans (h.base.keep .r12 (by simp [keepRegs]))
    · exact (hkeep .r13 (by simp)).trans (h.base.keep .r13 (by simp [keepRegs]))
    · exact (reg_of hm hrsi).trans (h.base.keep .rsi (by simp [keepRegs]))
  by_cases hlt : n' < n
  · -- An earlier store, at another position.
    have hne : dstp n' ≠ dstp n := fun he ↦ by have := dstp_inj (by omega) hn he; omega
    have hd' := dstp_lt (n := n') (by omega)
    refine wordBytes_keep hs (h.out n' hlt w hw) fun t ht hin ↦ ?_
    rw [addr_add, inRange_iff (by omega), e2, toNat_off hno (by omega)] at hin
    omega
  · -- This store.
    have he : n' = n := by omega
    subst he
    have hwb := wordBytes_of_findWrite hm hb (o := 8 * w) (by omega) (v := fSym w) fun t ht ↦ by
      have := hby (8 * w + t) (List.mem_range.mpr (by omega))
      rwa [show (8 * w + t) / 8 = w by omega, show (8 * w + t) % 8 = t by omega] at this
    obtain ⟨l0, l1⟩ := s_loads hpre hn h hw
    rw [fSym_eval l0 l1, addr_add] at hwb
    rw [outW, UInt64.toBitVec_xor, show 8 * (8 * dstp n' + w) = 64 * dstp n' + 8 * w by omega]
    exact hwb

/-- **A store** (`191`): `out`'s position `dstp n`; back to `191`, through the next lane's head, or
out to `212` after the last. -/
theorem store_step (hp : Placed code k) (hpre : Pre m0) {n : Nat} (hn : n < 1600) {d : MachineData}
    (h : SInv m0 n d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦
      (n + 1 < 1600 ∧ s.pc = Host.addrOf (k + 191) ∧ SInv m0 (n + 1) s.data) ∨
      (n + 1 = 1600 ∧ s.pc = Host.addrOf (k + 212) ∧ Base m0 s.data ∧ OutDone m0 1600 s.data))
      ⟨d, Host.addrOf (k + 191)⟩ := by
  have hwf := s_wf hpre hn h
  have hpi := keccakPi_lt (n / 64) (by omega)
  have hw1 := wF_words
  obtain ⟨b1, f1, si1, di1, e1, r1, d1, c1, si2, di2, c2, d2⟩ := wF_regs
  have hv45 : (Sym.var 45).eval (sEnv m0 n d) = BitVec.ofNat 64 (64 * (n % 64)) := h.r15
  have hv46 : (Sym.var 46).eval (sEnv m0 n d) = BitVec.ofNat 64 (n / 64 + 1) := h.rdx
  have hc45 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 45)) (.lit 4096)).eval
      (sEnv m0 n d) = decide (64 + 64 * (n % 64) = 4096) :=
    eval_cmp_eq (eval_lit_add hv45 64) (by omega) (by decide)
  have hc46 : (SBool.cmp .eq .W64 (.var 46) (.lit 25)).eval (sEnv m0 n d) = decide (n / 64 + 1 = 25) :=
    eval_cmp_eq hv46 (by omega) (by decide)
  refine ProverAsm.Runtime.walk_thenIn hp wF hwf (.of ⟨ProverAsm.Runtime.roIn (show 0 ∈ [0, 1] by decide) (a_in
      (by omega)),
    ProverAsm.Runtime.roIn (show 1 ∈ [0, 1] by decide) fun i hi ↦ (stack_in (by omega) i hi).1,
    ProverAsm.Runtime.rwIn (out_in (by have := dstp_lt hn; omega)), trivial⟩) ⟨trivial, trivial, trivial, trivial,
        trivial⟩ rfl (s_match hn h)
    ⟨fun s ⟨_, hcs, _⟩ ↦ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ ?_,
      fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · -- The bounds check does not fail.
    have hb : boundF (BitVec.ofNat 64 (64 * keccakPi (n / 64))) = true := by
      rw [← h.r14]; exact hcs.1
    rw [bound_ok _ hpi] at hb
    cases hb
  · -- The next position of the lane.
    have hz : ¬ 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = true := by rw [← hc45]; exact hcs.1
      simpa using hce
    obtain ⟨hB', hdd, hout⟩ := s_leaf hpre hn h hm (hw1 _ List.mem_cons_self).1
      (hw1 _ List.mem_cons_self).2 si1
    have hkeep : ∀ r ∈ [Reg64.rsp, .rbp, .r12, .r13, .r8, .r9, .r10], reg s.data r = reg d r :=
      fun r hr ↦ reg_of hm (keeps_get (hw1 _ List.mem_cons_self).2 hr)
    have hq : (n + 1) / 64 = n / 64 := by omega
    have hr : (n + 1) % 64 = n % 64 + 1 := by omega
    refine .inl ⟨by omega, hpc, ⟨hB', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdd, hout⟩⟩
    · rw [reg_of hm b1, eval_add_lit (show (Sym.var 40).eval (sEnv m0 n d) = _ from h.rbx) 1, hq, hr,
        Nat.add_assoc]
    · rw [reg_of hm f1, hq]; exact h.r14
    · rw [reg_of hm di1, hq]; exact h.rdi
    · rw [reg_of hm e1, hq]; exact h.r11
    · rw [reg_of hm r1, eval_lit_add hv45 64, hr]
      congr 1
      omega
    · rw [reg_of hm d1, hq]; exact h.rdx
    · rw [reg_of hm c1, hq]; exact h.rcx
    · exact (hkeep .r8 (by simp)).trans h.r8
    · exact (hkeep .r9 (by simp)).trans h.r9
    · exact (hkeep .r10 (by simp)).trans h.r10
  · -- The next lane's head.
    have hL : ¬ n / 64 + 1 = 25 := by
      have hce : (!decide (n / 64 + 1 = 25)) = true := by rw [← hc46]; exact hcs.1
      simpa using hce
    have hz : 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = false := by rw [← hc45]; exact hcs.2.1
      simpa using hce
    have hS2 := hw1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hB', hdd, hout⟩ := s_leaf hpre hn h hm hS2.1 hS2.2 si2
    have hkeep : ∀ r ∈ [Reg64.rsp, .rbp, .r12, .r13, .r8, .r9, .r10], reg s.data r = reg d r :=
      fun r hr ↦ reg_of hm (keeps_get hS2.2 hr)
    have hn1 : n + 1 = 64 * (n / 64 + 1) := by omega
    have hH : HInv m0 (n / 64 + 1) s.data := by
      refine ⟨hB', (reg_of hm d2).trans h.rdx, ?_, ?_, (hkeep .r8 (by simp)).trans h.r8,
        (hkeep .r9 (by simp)).trans h.r9, (hkeep .r10 (by simp)).trans h.r10, hdd, ?_⟩
      · rw [reg_of hm c2]
        show BitVec.ofNat 64 4096 + reg d .rcx = _
        rw [h.rcx]
        exact lit_add_ofNat _ (by omega)
      · rw [reg_of hm di2]
        show BitVec.ofNat 64 4096 + reg d .rdi = _
        rw [h.rdi]
        exact lit_add_ofNat _ (by omega)
      · rw [← hn1]; exact hout
    obtain ⟨d', pc⟩ := s
    simp only at hpc
    subst hpc
    refine (head_step hp hpre (by omega) hH).monoR fun s' ⟨hpc', h'⟩ ↦ .inl ⟨by omega, hpc', ?_⟩
    rw [hn1]
    exact h'
  · -- After the last store.
    have hL : n / 64 + 1 = 25 := by
      have hce : (!decide (n / 64 + 1 = 25)) = false := by rw [← hc46]; exact hcs.1
      simpa using hce
    have hz : 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = false := by rw [← hc45]; exact hcs.2.1
      simpa using hce
    have hS2 := hw1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hB', -, hout⟩ := s_leaf hpre hn h hm hS2.1 hS2.2 si2
    have hn1 : n + 1 = 1600 := by omega
    exact .inr ⟨hn1, hpc, hB', hn1 ▸ hout⟩

/-- **The stores** (`178 → 212`): all 1600 positions of `out`. -/
theorem store_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (h : HInv m0 0 d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 212) ∧ Base m0 s.data ∧
      OutDone m0 1600 s.data) ⟨d, Host.addrOf (k + 178)⟩ :=
  (head_step hp hpre (by decide) h).bindR fun ⟨d', pc⟩ ⟨hpc, h'⟩ ↦ by
    simp only at hpc
    subst hpc
    exact count_loop (N := 1600) (P := fun n st ↦ st.pc = Host.addrOf (k + 191) ∧ SInv m0 n st.data)
      (fun n st hn ⟨hpc, h⟩ ↦ by
        obtain ⟨d, pc⟩ := st
        simp only at hpc
        subst hpc
        exact (store_step hp hpre hn h).monoR fun s hs ↦ hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩) 1599 0 _ rfl ⟨rfl, h'⟩

end

end

end ProverAsm.Witness.X64.Linear
