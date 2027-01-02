module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Next
public import ProverAsm.Bus.X64.Products.VMessage.Load.Flush
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.Edges

/-!
# `vertical::message`'s task: the entry and the realignment

`entry_at`: the entry cut `entryT` (the frame, the result, the environment's block, the label
regions, each of its kind, `entry_inK`) from `VMessagePre`. `en_step`: the prologue to `f` (`PF`:
`Bs`, the groups' count's word and the `SplitEq`'s header at their environment words). `ft_step`:
from `f` to the loop's body `lc` at the task's first group, `LP` with the message `Message::new`
(`msgAt_first`), the accumulators and the totals zero; the exit before the loop never (the task's
first group is below its last).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bsub bmul band bshl bshr bult)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 elabs

/-- The entry's regions' kinds: the frame, the result, the environment's block, the label regions. -/
def entryKs : List Kd := [.frm, .out 0, .rd, .rd, .rd, .rd]

/-- The kinds of `f`'s regions: the base ones', the groups' count's word, the `SplitEq`'s header. -/
def ksF : List Kd := ksB ++ [.rd, .rd]

/-- At `f`: `Bs`, the groups' count's word (region 8) and the `SplitEq`'s header (region 9) at their
environment words. -/
def PF [Kraken.Labels] (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Bs S m0 g d ∧ g 36 = envW m0 0 ∧ g 23 = envW m0 1

end

public section

theorem f_kinds : kindsOk f ksF 6 = true := by decide

/-- The table's bytes: its words `tab0`, `tab1`, twice. -/
theorem tbl_bytes : ∀ w ∈ labW.drop 1, ∀ i < 8,
    (reduceNibbles ++ reduceNibbles)[w.off + i]? =
      some (Sym.byteOf (BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0)) i) := by
  decide +kernel

/-- The shift count of the first group's block: `(61 + loBits) & 63`, `loBits - 3`. -/
theorem sh8 : ∀ n < 67, 3 ≤ n →
    shiftCount .W64 (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BinOp.apply .add .W8 (BitVec.ofNat 64 61) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)))) =
      shiftCount .W64 (BitVec.ofNat 64 (n - 3)) := by
  decide

/-- A right shift reads its count's low six bits. -/
theorem shr_cnt (x : BitVec 64) {y y' : BitVec 64} (h : shiftCount .W64 y = shiftCount .W64 y') :
    BinOp.apply .shr .W64 x y = BinOp.apply .shr .W64 x y' := by
  simp only [BinOp.apply, h]

theorem shlN {a n : Nat} (hn : n < 64) (h : a * 2 ^ n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (a * 2 ^ n) := by
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)) h
  rw [bshl _ hn]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_of ha, toNat_of h, Nat.mod_eq_of_lt h]

/-- The message before the task's first group: `Message::new`. -/
theorem msgAt_first {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat} :
    msgAt values ones eq task (task * Vertical.TASK) = Vertical.Message.new eq (task * Vertical.TASK) := by
  unfold msgAt
  rw [Nat.sub_self]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

theorem g0_lab {j : Nat} (hj : j < elabs.length) :
    g0 m0 (18 + j) = (Kraken.Labels.label! elabs[j].1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by omega⟩]
  simp

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entryT.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 96), (reg m0 .rsi, 48), (gotAddr "memcpy", 8),
        ((Kraken.label! ".LCPI396_0").toBitVec, 32), ((Kraken.label! oneLabel).toBitVec, 16)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 96), (g0 m0 4, 48), (g0 m0 (18 + 0), 8), (g0 m0 (18 + 1), 32),
    (g0 m0 (18 + 2), 16)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl,
    g0_reg, g0_lab (by decide), g0_lab (by decide), g0_lab (by decide)]
  rfl

/-- A range of a label region. -/
theorem lab_inK (hpre : VMessagePre rt S values ones eq task inp m0) {x : BitVec 64 × Nat} (hx : x ∈ labRs)
    {len : Nat} (hl : len ≤ x.2) : InK S inp (outs m0) labRs m0 .rd x.1 len :=
  inK_lab (labs_ok hpre) hx le_rfl (by omega)

/-- **The entry's regions are of their kinds** (`entryKs`). -/
theorem entry_inK (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) :
    ∀ r b len, (entryT.envAt k (g0 m0) m0).regions[r]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (entryKs.getD r .frm) b len ∧ 0 < len := by
  intro r b len h
  have h48 := TaskPre.rsp_sub_toNat hpre.1 hS
  have hst := TaskPre.stack hpre.1
  rw [entry_regions] at h
  match r, h with
  | 0, h =>
    cases h
    exact ⟨inK_frm hpre.1 hS (by rw [h48]) (by rw [h48]; omega), by decide⟩
  | 1, h =>
    cases h
    exact ⟨inK_out hpre.1 (j := 0) (q := (reg m0 .rdi, 96)) rfl le_rfl le_rfl, by decide⟩
  | 2, h =>
    cases h
    obtain ⟨hnw, hm, hw⟩ := envblk hpre
    exact ⟨inK_inp hnw hm hw, by decide⟩
  | 3, h =>
    cases h
    exact ⟨lab_inK hpre (x := (gotAddr "memcpy", 8)) (by simp [labRs]) le_rfl, by decide⟩
  | 4, h =>
    cases h
    exact ⟨lab_inK hpre (x := ((Kraken.label! ".LCPI396_0").toBitVec, (reduceNibbles ++ reduceNibbles).length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨(".LCPI396_0", reduceNibbles ++ reduceNibbles), by simp [consts], rfl⟩))
      (show 32 ≤ (reduceNibbles ++ reduceNibbles).length by decide), by decide⟩
  | 5, h =>
    cases h
    exact ⟨lab_inK hpre (x := ((Kraken.label! oneLabel).toBitVec, (wordsLE [1, 0, 0]).length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨(oneLabel, wordsLE [1, 0, 0]), by simp [consts], rfl⟩))
      (show 16 ≤ (wordsLE [1, 0, 0]).length by decide), by decide⟩
  | _ + 6, h => cases h

/-- **At the entry.** -/
theorem entry_at (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) entryT (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hL := labs_ok hpre
  have hin := entry_inK (k := k) hpre hS
  have hlen : ∀ {r b n}, (entryT.envAt k (g0 m0) m0).regions[r]? = some (b, n) → r < 6 := fun {r b n} h => by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [entry_regions] at this
    simpa using this
  have hko : ∀ r, (entryKs.getD r .frm).outer = false := fun r => by
    rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl
  have hwf : (entryT.envAt k (g0 m0) m0).WFRo := by
    refine ⟨fun r b n h => (hin r b n h).1.1, fun r b n h => (hin r b n h).1.2.1,
      fun r r' b b' n n' hw hne h h' => ?_⟩
    have hr : r < 2 := by
      have := hlen h
      by_contra hc
      exact hw (show r ∈ [2, 3, 4, 5] by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have hr' := hlen h'
    have hap := fun (hk : (entryKs.getD r .frm).apart (entryKs.getD r' .frm) = true) =>
      kd_apart hpre.1 hL hS hk (hin r b n h).2 (hin r' b' n' h').2 (hin r b n h).1 (hin r' b' n' h').1
    have hk : (entryKs.getD r .frm).apart (entryKs.getD r' .frm) = true := by
      interval_cases r <;> interval_cases r' <;> first | exact absurd rfl hne | rfl
    have := hap hk
    unfold Apart at this
    omega
  refine At2.entry2 hwf (fun w hw j hj => ?_)
    (fun r b n h j hj ho => absurd ((kb_out hpre.1 hL hS ((hin r b n h).1.2.2 j hj)).mp ho) (by rw [hko]; decide))
    hpre.1.1
  have hb0 : (entryT.envAt k (g0 m0) m0).base 3 = gotAddr "memcpy" :=
    entry_label_base (lw := labW) (j := 0) (by decide)
  have hb1 : (entryT.envAt k (g0 m0) m0).base 4 = (Kraken.label! ".LCPI396_0").toBitVec :=
    entry_label_base (lw := labW) (j := 1) (by decide)
  have hw' : w ∈ (⟨3, 0, 8, .label "memcpy"⟩ : Write) :: labW.drop 1 := hw
  rcases List.mem_cons.mp hw' with rfl | hw
  · show m0.dmem.get? ((entryT.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + j)) = _
    rw [hb0, Nat.zero_add]
    exact hpre.1.2.2.2.2.1.byte (by simp) hj
  · have hw4 : w.r = 4 ∧ w.n = 8 := by
      simp only [labW, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    show m0.dmem.get? ((entryT.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval (entryT.envAt k (g0 m0) m0)) j)
    rw [hw4.1]
    rw [hw4.2] at hj
    have hbyte := tbl_bytes w hw j hj
    have hv : w.v.eval (entryT.envAt k (g0 m0) m0) =
        BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0) := by
      simp only [labW, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    rw [hv, hb1]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hbyte
    obtain ⟨htab, -⟩ := hpre.1.2.2.2.1
    rw [(htab (".LCPI396_0", reduceNibbles ++ reduceNibbles) (consts_ok _ (by simp [consts])).1).1.1 _ hlt, heq]
    rfl

/-- **The environment's word `j`, loaded** from region `r` (the environment's block), in a memory
that agrees with the entry's on the inputs. -/
theorem env_load (hpre : VMessagePre rt S values ones eq task inp m0) {env : Env}
    (hk : ∀ a, inp a → env.mem0.get? a = m0.dmem.get? a) {r : Nat} (hb : env.base r = reg m0 .rsi) {j n : Nat}
    (hj : j < 6) (hu : UsizeAt m0.dmem (off (reg m0 .rsi) (8 * j)) n) : env.load r (8 * j) 8 = BitVec.ofNat 64 n := by
  have hw := within_sub (envblk hpre).2.2 (o := 8 * j) (len := 8) (by omega)
  have hl : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length = 8 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  refine load_usize ?_
  rw [hb]
  exact ⟨hu.1, bytesAt_keep hu.2 fun i hi => hk _ (hw i (by omega))⟩

/-- The environment's pointer word `j`, loaded: `envW m0 j`. -/
theorem env_ptr (hpre : VMessagePre rt S values ones eq task inp m0) {env : Env}
    (hk : ∀ a, inp a → env.mem0.get? a = m0.dmem.get? a) {r : Nat} (hb : env.base r = reg m0 .rsi) {j : Nat}
    (hj : j < 6) {p : BitVec 64} (hp : PtrAt m0.dmem (off (reg m0 .rsi) (8 * j)) p) :
    env.load r (8 * j) 8 = envW m0 j := by
  rw [env_load hpre hk hb hj hp, ← ofNat_toNat64]
  exact (ProverAsm.Bus.X64.FoldWindow.ptr_word hp).symm

/-- The local area's base and the table's alignment, from `Bs`. -/
theorem bs_baseG (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) : BaseG g := by
  have hlt := locTop_le hpre hS
  obtain ⟨htab, -⟩ := hpre.1.2.2.2.1
  have htal := (htab (".LCPI396_0", reduceNibbles ++ reduceNibbles) (consts_ok _ (by simp [consts])).1).1.2
  refine ⟨hB.ret, by rw [hB.loc]; omega, ?_⟩
  rw [hB.tab]
  simpa [tableAlign] using htal

/-- `Bs` at `f`: the local area's base the realigned RSP less 5696. -/
theorem en_bs (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {d : MachineData}
    (hdf : d.df = false) (hmem : SameOutside m0.dmem d.dmem (Wr S m0)) :
    Bs S m0 (gOf σF (entryT.envAt k (g0 m0) m0)) d := by
  have hlt := locTop_le hpre hS
  have hrl := realign_toNat hpre.1 (by omega)
  have hb0 : (entryT.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 := by
    show (((entryT.envAt k (g0 m0) m0).regions[0]?).map (·.1)).getD 0 = _; rw [entry_regions]; rfl
  have e21 : (gOf σF (entryT.envAt k (g0 m0) m0) 21).toNat = locTop m0 - 5696 := by
    show (BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((entryT.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 5696)).toNat = _
    rw [bsub, band, hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hrl]; omega), hrl]
  refine ⟨hdf, hmem, e21, ?_, ?_, ?_, ?_⟩
  · show BinOp.apply .sub .W64 (rspF.eval _) (BitVec.ofNat 64 8) = _
    rw [bsub]
    rfl
  · exact g0_lab (m0 := m0) (j := 0) (by decide)
  · exact g0_lab (m0 := m0) (j := 1) (by decide)
  · exact g0_lab (m0 := m0) (j := 2) (by decide)

/-- **The prologue** to `f`: the frame pushed, RSP realigned, the local area and the return slot new
on the stack, the groups' count's word and the `SplitEq`'s header new read-only regions. -/
theorem en_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) :
    Eventually C.tr
      (fun st => ∃ g, At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) f (PF S m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (by omega)
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have h48 := TaskPre.rsp_sub_toNat hpre.1 (n := 48) (by omega)
  refine At2.walkWr hp hA (wIn_of (l := [(17, 56), (5, 96)]) (by decide) fun p h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact wIn_frame (outs := [(reg m0 .rdi, 96)]) hA.fixed (show 48 ≤ S by omega)
    · show ∀ i < 96, C.Wr (g0 m0 5 + BitVec.ofNat 64 i)
      rw [show g0 m0 5 = reg m0 .rdi from hA.fixed.regs .rdi]
      exact wIn_out (m0 := m0) (S := S) (outs := [(reg m0 .rdi, 96)]) (List.mem_singleton_self _)) (cuts := [f.i]) (jt := jt) wEn ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entryT.envAt k (g0 m0) m0
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have hb0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 48 := by
    show ((env.regions[0]?).map (·.1)).getD 0 = _; rw [hr]; rfl
  have hb2 : env.base 2 = reg m0 .rsi := by
    show ((env.regions[2]?).map (·.1)).getD 0 = _; rw [hr]; rfl
  obtain ⟨gp, e, op, vp, hg, he, -, -, hgnw, -, -, -, hcnt, -, -, -, -, hgw, -, -⟩ := env_m0 hpre
  have hg0 : PtrAt m0.dmem (off (reg m0 .rsi) (8 * 0)) gp := by
    rwa [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]
  have ew0 : envW m0 0 = gp := ProverAsm.Bus.X64.FoldWindow.ptr_word hg0
  have e36 : gOf σF env 36 = envW m0 0 := env_ptr hpre (fun _ _ => rfl) hb2 (j := 0) (by decide) hg0
  have e23 : gOf σF env 23 = envW m0 1 := env_ptr hpre (fun _ _ => rfl) hb2 (j := 1) (by decide) he
  -- `Bs` at `f`
  have hww : writesWithin wEn.S0 [(0, 0, 48)] = true := by
    have h := edgeE
    simp only [edgeOk2, Bool.and_eq_true] at h
    exact h.1.1.2
  have hmem : SameOutside m0.dmem st'.data.dmem (Wr S m0) :=
    (hm.sameOutside_within hA.wf hww).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      have hb' : env.regions[0]? = some (b, sz) := hb
      rw [hr] at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [h48] at h1 h2
      exact .inl ((scratch_iff hpre).mpr ⟨by omega, by omega⟩)
  have hB' : Bs S m0 (gOf σF env) st'.data := en_bs hpre hS (hm.df.trans hpre.1.1) hmem
  have hf' : Fixed m0 48 (gOf σF env) :=
    hA.fixed.of_low fun j hj => by rw [ProverAsm.Bus.X64.FoldWindow.gOf_low (by decide) hj]; rfl
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hbase : ∀ r b len, r < 8 → (f.regions (gOf σF env))[r]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (ksF.getD r .frm) b len ∧ 0 < len := fun r b len hr h => by
    have := base_inK hpre hS hB' hf' (c := f) rfl r hr b len h
    rwa [show ksF.getD r .frm = ksB.getD r .frm by
      simp only [ksF, List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < ksB.length by
        simp [ksB]; omega)]]
  let fe := f.envAt k (gOf σF env) st'.data
  have hfb2 : fe.base 2 = reg m0 .rsi := by
    rw [Env.base_eq (show fe.regions[2]? = some (gOf σF env Reg64.rsi.idx, 48) from rfl), hf'.regs]
  have hkf : ∀ a, inp a → fe.mem0.get? a = m0.dmem.get? a := fun a ha =>
    hmem a (inp_not_wr hpre (by omega) ha)
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 6) (lim := [(0, 0, 48)]) edgeE
    (fresh_by hpre.1 (labs_ok hpre) (by omega) hk ksF f_kinds (fun r b len hr h => ?_)
      (fun r b len hr h => hbase r b len (by omega) h)) ?_
    (fun q hq => base_bounds hpre hS hB' (B := f) rfl q hq) (fun a h => ?_) ⟨hB', e36, e23⟩⟩
  · rcases (show r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ 10 ≤ r by omega) with rfl | rfl | rfl | rfl | hr10
    · exact hbase 6 b len (by omega) h
    · exact hbase 7 b len (by omega) h
    · have h' : some (gOf σF env 36, 8) = some (b, len) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [e36, ew0]
      exact ⟨inK_inp hgnw (ProverAsm.Bus.X64.Products.UsizeAt.mapped hcnt) hgw, by decide⟩
    · have h' : some (gOf σF env 23, 80) = some (b, len) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [e23]
      exact eqh_obj hpre
    · rw [Cut.regions_get, List.getElem?_eq_none (by show f.rs.length ≤ r; simp [f, baseRs, envRs]; omega)] at h
      cases h
  · intro q hq
    simp only [f, envAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact base_alias hB' (B := f) rfl
    · show fe.load 2 (8 * 0) 8 = fe.base 8 + BitVec.ofInt 64 0
      rw [env_ptr hpre hkf hfb2 (j := 0) (by decide) hg0, Env.base_eq (show fe.regions[8]? = some (gOf σF env 36, 8) from rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e36]
    · show fe.load 2 (8 * 1) 8 = fe.base 9 + BitVec.ofInt 64 0
      rw [env_ptr hpre hkf hfb2 (j := 1) (by decide) he, Env.base_eq (show fe.regions[9]? = some (gOf σF env 23, 80) from rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e23]
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · left
      have hq' : q ∈ [(0, 0, 48)] := hq
      obtain rfl := List.mem_singleton.mp hq'
      exact ⟨(0, 0, 48), List.mem_singleton_self _, b, sz, by
        have hb' : env.regions[0]? = some (b, sz) := hb
        rw [hr] at hb'
        rw [show fe.regions[0]? = some (gOf σF env 17, 56) from rfl, show gOf σF env 17 = g0 m0 17 from rfl, g0_17]
        exact hb', h1, h2⟩
    · exact h.elim

/-- At `f`: the environment's block, the groups' count's word and the `SplitEq`'s header as regions
2, 8 and 9; RDX the task. -/
theorem f_env (hpre : VMessagePre rt S values ones eq task inp m0) {g : Nat → BitVec 64} {d : MachineData}
    (hf : Fixed m0 48 g) (h36 : g 36 = envW m0 0) (h23 : g 23 = envW m0 1) :
    (f.envAt k g d).base 2 = reg m0 .rsi ∧ (f.envAt k g d).base 8 = envW m0 0 ∧
      (f.envAt k g d).base 9 = envW m0 1 ∧ g 3 = BitVec.ofNat 64 task := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Env.base_eq (show (f.envAt k g d).regions[2]? = some (g Reg64.rsi.idx, 48) from rfl), hf.regs]
  · rw [Env.base_eq (show (f.envAt k g d).regions[8]? = some (g 36, 8) from rfl), h36]
  · rw [Env.base_eq (show (f.envAt k g d).regions[9]? = some (g 23, 80) from rfl), h23]
  · rw [show g 3 = reg m0 .rdx from hf.regs .rdx, ofNat_toNat64 (reg m0 .rdx), hpre.2.1]

/-- The task's first group and last at `f`. -/
theorem f_first (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) (hf : Fixed m0 48 g) (h36 : g 36 = envW m0 0) (h23 : g 23 = envW m0 1) :
    firstS.eval (f.envAt k g d) = BitVec.ofNat 64 (task * 32) ∧
      lastS.eval (f.envAt k g d) = BitVec.ofNat 64 (lastG values task) := by
  obtain ⟨-, hb8, -, e3⟩ := f_env (k := k) (d := d) hpre hf h36 h23
  obtain ⟨gp, e, op, vp, hg, -, -, -, -, -, -, -, hcnt, -, -, -, -, hgw, -, -⟩ := env_m0 hpre
  have hg0 : PtrAt m0.dmem (off (reg m0 .rsi) (8 * 0)) gp := by
    rwa [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]
  have ew0 : envW m0 0 = gp := ProverAsm.Bus.X64.FoldWindow.ptr_word hg0
  have hT : task * 32 < (values.size + 63) / 64 := hpre.2.2.1
  have hv := hpre.2.2.2.1
  have eF : firstS.eval (f.envAt k g d) = BitVec.ofNat 64 (task * 32) := by
    show BinOp.apply .shl .W64 (g 3) (BitVec.ofNat 64 5) = _
    rw [e3]
    exact shlN (by decide) (by omega)
  have LC : (f.envAt k g d).load 8 0 8 = BitVec.ofNat 64 ((values.size + 63) / 64) :=
    load_inp hpre (by omega) hB rfl (rr := 8) (o := 0) (by rw [hb8, ew0]; exact BitVec.add_zero gp) hgw hcnt
  refine ⟨eF, ?_⟩
  show (if CmpOp.apply .ult .W64 ((f.envAt k g d).load 8 0 8)
      (BinOp.apply .add .W64 (firstS.eval (f.envAt k g d)) (BitVec.ofNat 64 32)) = true
    then (f.envAt k g d).load 8 0 8 else BinOp.apply .add .W64 (firstS.eval (f.envAt k g d)) (BitVec.ofNat 64 32)) = _
  rw [LC, eF, badd, ← BitVec.ofNat_add, bult, toNat_of (by omega), toNat_of (by omega)]
  show _ = BitVec.ofNat 64 (min (task * 32 + 32) ((values.size + 63) / 64))
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> congr 1 <;> omega

/-- R13 at the first group. -/
theorem f_r13 (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) (hf : Fixed m0 48 g) (h36 : g 36 = envW m0 0) (h23 : g 23 = envW m0 1) :
    r13S.eval (f.envAt k g d) = envW m0 4 + BitVec.ofNat 64 (1536 * (task * Vertical.TASK) + 1360) := by
  obtain ⟨hb2, -, -, e3⟩ := f_env (k := k) (d := d) hpre hf h36 h23
  obtain ⟨gp, e, op, vp, -, -, -, -, -, -, hvp, -⟩ := env_m0 hpre
  have hk : ∀ a, inp a → (f.envAt k g d).mem0.get? a = m0.dmem.get? a := fun a ha =>
    hB.mem a (inp_not_wr hpre (by omega) ha)
  have hT : task * 32 < (values.size + 63) / 64 := hpre.2.2.1
  have hv := hpre.2.2.2.1
  have e4 : (f.envAt k g d).load 2 (8 * 4) 8 = envW m0 4 := env_ptr hpre hk hb2 (j := 4) (by decide) hvp
  show BinOp.apply .add .W64 (BitVec.ofNat 64 1360) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
    (BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 14))
    ((f.envAt k g d).load 2 (8 * 4) 8)) = _
  rw [e4, e3]
  simp only [badd, bmul]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, shlN (by decide) (by omega),
    BitVec.add_comm (BitVec.ofNat 64 ((task + task * 2) * 2 ^ 14)) (envW m0 4), ← BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 1360) (envW m0 4), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  simp only [Vertical.TASK]
  ring

/-- **The loop's words at the first group**: `LoopQ` under the edge from `f`. -/
theorem f_loopQ (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) (hf : Fixed m0 48 g) (h36 : g 36 = envW m0 0) (h23 : g 23 = envW m0 1) :
    LoopQ values ones eq task m0 (task * Vertical.TASK) (msgAt values ones eq task (task * Vertical.TASK))
      (gOf (σAt wFt.S1 lc 23) (f.envAt k g d)) := by
  obtain ⟨s23, s24, s25, s26, s27, s28, s29, s30, s31⟩ := σFt_vals
  obtain ⟨hb2, -, hb9, -⟩ := f_env (k := k) (d := d) hpre hf h36 h23
  obtain ⟨eF, eL⟩ := f_first (k := k) hpre hS hB hf h36 h23
  obtain ⟨gp, e, op, vp, -, he, hop, -, -, hl, hvp, hvs, -⟩ := env_m0 hpre
  have hk : ∀ a, inp a → (f.envAt k g d).mem0.get? a = m0.dmem.get? a := fun a ha =>
    hB.mem a (inp_not_wr hpre (by omega) ha)
  have hT : task * 32 < (values.size + 63) / 64 := hpre.2.2.1
  have hv := hpre.2.2.2.1
  have hfit := hpre.2.2.2.2.1
  have hlast : task * 32 < lastG values task := by unfold lastG; simp only [Vertical.TASK]; omega
  have hlg : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _
  have hol : ones.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) (ones_len hpre (by omega))
  have LB : (f.envAt k g d).load 9 72 1 = BitVec.ofNat 64 eq.loBits :=
    loadW_inp hpre (by omega) hB rfl (by rw [hb9]) (within_sub (eqh_within hpre) (by omega))
      (eq8_facts hpre).2.2.1 (by decide) (Nat.lt_of_lt_of_le hfit.2.1 (by decide))
  refine ⟨by rw [gOf_some s23]; exact env_ptr hpre hk hb2 (j := 1) (by decide) he,
    by rw [gOf_some s25, eL]; exact toNat_of (by omega),
    by rw [gOf_some s26]; show ((f.envAt k g d).load 2 (8 * 5) 8).toNat = _
       rw [env_load hpre hk hb2 (j := 5) (by decide) hvs]; exact toNat_of (by omega),
    by rw [gOf_some s27]; exact env_ptr hpre hk hb2 (j := 4) (by decide) hvp,
    by rw [gOf_some s28]; show ((f.envAt k g d).load 2 (8 * 3) 8).toNat = _
       rw [env_load hpre hk hb2 (j := 3) (by decide) hl]; exact toNat_of hol,
    by rw [gOf_some s31]; exact env_ptr hpre hk hb2 (j := 2) (by decide) hop,
    by rw [gOf_some s29, eF]; exact toNat_of (by omega),
    by rw [gOf_some s30]; exact f_r13 hpre hS hB hf h36 h23,
    le_rfl, hlast, ?_, fun i hi => ?_⟩
  · rw [gOf_some s24, msgAt_first]
    show (BinOp.apply .shr .W64 (firstS.eval (f.envAt k g d)) (BinOp.apply .merge .W8
      (UnOp.apply (.zext .W8) .W32 ((f.envAt k g d).load 9 72 1))
      (BinOp.apply .add .W8 (BitVec.ofNat 64 61) (UnOp.apply (.zext .W8) .W32 ((f.envAt k g d).load 9 72 1))))).toNat = _
    have hs := shr_grp (g := fun _ => BitVec.ofNat 64 (task * 32)) (j := task * 32) (toNat_of (by omega))
      (shift_lt hpre)
    rw [LB, eF, shr_cnt _ (sh8 _ hfit.2.1 hfit.1)]
    rw [show eq.loBits - 3 = shiftOf eq from rfl, hs]
    exact toNat_of (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  · rw [gOf_some (by rw [show 348 + i = 300 + (48 + i) by omega]; exact σFt_zero (48 + i) (by omega) :
      (σAt wFt.S1 lc 23).lookup (348 + i) = some (.lit 0)), msgAt_first]
    exact (ProverAsm.Bus.X64.Products.Closure.lwk_zero _).symm

/-- The accumulators zero: the sums of `Message::new`. -/
theorem f_acc {env : Env} :
    AccInv accFacts (gOf (σAt wFt.S1 lc 23) env) (msgN (Vertical.Message.new eq (task * Vertical.TASK)).sums) := by
  have hz : ∀ i < 48, gOf (σAt wFt.S1 lc 23) env (300 + i) = 0#64 := fun i hi => by
    rw [gOf_some (σFt_zero i (by omega))]; rfl
  intro kk hkk c hc
  refine ⟨_, _, _, _, accGhost kk hkk c hc 0 (by decide), accGhost kk hkk c hc 1 (by decide),
    accGhost kk hkk c hc 2 (by decide), accGhost kk hkk c hc 3 (by decide), ?_⟩
  have hz' : ∀ w < 4, gOf (σAt wFt.S1 lc 23) env (300 + 12 * kk + 4 * c + w) = 0#64 := fun w hw => by
    rw [show 300 + 12 * kk + 4 * c + w = 300 + (12 * kk + 4 * c + w) by omega]
    exact hz _ (by omega)
  rw [hz' 0 (by decide), hz' 1 (by decide), hz' 2 (by decide), hz' 3 (by decide), BitVec.xor_self,
    ProverAsm.Bus.X64.Products.Closure.red_zero]
  simp only [msgN, hkk, dite_true]
  exact (ProverAsm.Bus.X64.Products.Closure.lwk_zero _).symm

/-- **From `f` to the loop's body** at the task's first group: `LP` with `Message::new`. -/
theorem ft_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) f (PF S m0) g st) :
    Eventually C.tr
      (AtL k S values ones eq task m0 lc (task * Vertical.TASK) (task * Vertical.TASK) (fun _ => True)) st := by
  obtain ⟨hB, h36, h23⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨eF, eL⟩ := f_first (k := k) (d := st.data) hpre hS hB hf h36 h23
  have hT : task * 32 < (values.size + 63) / 64 := hpre.2.2.1
  have hlast : task * 32 < lastG values task := by unfold lastG; simp only [Vertical.TASK]; omega
  have hlg : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _
  have hv := hpre.2.2.2.1
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1) (cuts := [lc.i, 2220]) (jt := jt) wFt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the exit before the loop: never
    exfalso
    have c := hc.1
    change (!CmpOp.apply .ult .W64 (firstS.eval (f.envAt k g st.data)) (lastS.eval (f.envAt k g st.data))) = true at c
    rw [eF, eL, bult, toNat_of (by omega), toNat_of (by omega)] at c
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at c
    exact c hlast
  · have keep : ∀ j, j < 23 → gOf (σAt wFt.S1 lc 23) (f.envAt k g st.data) j = g j := fun j hj =>
      gOf_none (lookup_none_of_ne fun q hq e => by have := σFt_keys q hq; omega)
    have hB' : Bs S m0 (gOf (σAt wFt.S1 lc 23) (f.envAt k g st.data)) st.data :=
      ⟨hB.df, hB.mem, by rw [keep 21 (by omega)]; exact hB.loc,
        by rw [keep 22 (by omega), keep 21 (by omega)]; exact hB.ret, by rw [keep 18 (by omega)]; exact hB.got,
        by rw [keep 19 (by omega)]; exact hB.tab, by rw [keep 20 (by omega)]; exact hB.one⟩
    have hr := fstep (B := lc) (σ := σAt wFt.S1 lc 23) (Q' := fun g' _ =>
        LoopQ values ones eq task m0 (task * Vertical.TASK) (msgAt values ones eq task (task * Vertical.TASK)) g' ∧
          BaseG g' ∧ AccInv accFacts g' (msgN (msgAt values ones eq task (task * Vertical.TASK)).sums) ∧ True)
      hpre hS hA (fun h => h.1) rfl rfl rfl rfl hm hpc edgeF (List.append_nil _).symm
      (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) σFt_low (by decide) edgeF_cov ksB (by decide) rfl
      (fun r b len hr h => (no_new8 rfl hr h).elim) (fun _ q hq => by cases hq) (fun q hq => by cases hq)
      ⟨f_loopQ hpre hS hB hf h36 h23, bs_baseG hpre hS hB', by rw [msgAt_first]; exact f_acc, trivial⟩
    exact .done _ ⟨_, { hr with p := ⟨⟨⟨hr.p.1, hr.p.2.1⟩, hr.p.2.2.1, hr.p.2.2.2.1⟩, trivial⟩ }⟩

end

end

end ProverAsm.Bus.X64.Products.VMessage
