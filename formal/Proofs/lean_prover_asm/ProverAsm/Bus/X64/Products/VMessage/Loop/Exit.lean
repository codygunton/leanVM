module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.ExitWalks
public import ProverAsm.Bus.X64.Products.VMessage.Load.Test
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.ExitWalks

/-!
# `vertical::message`'s task: the exit

From the exit `ex` (the last group done, the message `msgAt lastG`): `memcpy` of the `Message` to its
copy at 2304 (`xm_step`, `MemcpySpec`), `flush` of the copy (`xf_step`, `FlushSpec`), its totals the
task's message (`messageTask_eq`), then their store to the result and the return (`ret_step`, the
contract's return).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (inBytes_getElem? flatMap_length_uniform)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The `Message`'s copy at 2304: its words the loop's ghosts (`msgG`). -/
def CopyW (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ q < 62, ∀ t < 8, d.dmem.get? (g 21 + BitVec.ofNat 64 (2304 + (8 * q + t))) = some (Sym.byteOf (g (msgG q)) t)

/-- The copy's totals after `flush` (ghosts 360 to 371): the task's message. -/
def TotX (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i (h : i < 12), g (360 + i) = lwk (i % 3) (Vertical.messageTask values ones eq task ⟨i / 3, by omega⟩)

/-- Where the task's run ends: the contract's return. -/
def Done [Host] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    TaskPost S [(reg m0 .rdi, 96)] (fun d ↦ MsgAt d (reg m0 .rdi) (Vertical.messageTask values ones eq task))
      m0 st.data

end

public section

/-- The `Message`'s words at the head's cuts. -/
theorem msg_memH : ∀ q < 62, (⟨6, 1792 + 8 * q, 8, .var (msgG q)⟩ : Write) ∈ head.words := by
  decide

theorem resX_find : ∀ i < 12, resX.find? (fun x => x.2.2 == 360 + i) = some (6, 2688 + 8 * i, 360 + i) := by
  decide

theorem resX_none {j : Nat} (h : j < 360 ∨ 372 ≤ j) : resX.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resX, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- **The exit's `memcpy`**: the `Message` copied to 2304, to `xm`. -/
theorem xm_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 5816 ≤ S) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) ex
      (fun g d => LP S values ones eq task m0 j (j + 1) g d ∧ j + 1 = lastG values task) g st) :
    Eventually C.tr (fun st =>
      ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) xm
        (fun g d => LP S values ones eq task m0 j (j + 1) g d ∧ (CopyW g d ∧ j + 1 = lastG values task)) g' st) st := by
  obtain ⟨⟨⟨hB, -⟩, -, -⟩, hlast⟩ := hA.p
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have t21 := hB.loc
  let env := ex.envAt k g st.data
  have h6 : env.regions[6]? = some (g 21, 5696) := rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := []) (jt := jt) wX ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4⟩ := wX_regs
  have hrsp : rspOf st1.data = g 21 - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r4]
    show env.base 6 + BitVec.ofInt 64 (-8) = _
    rw [Env.base_eq h6, show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
  have hrdi : reg st1.data .rdi = g 21 + BitVec.ofNat 64 2304 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ r1]
    show env.base 6 + BitVec.ofInt 64 2304 = _
    rw [Env.base_eq h6]
    rfl
  have hrsi : reg st1.data .rsi = g 21 + BitVec.ofNat 64 1792 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r2]
    show env.base 6 + BitVec.ofInt 64 1792 = _
    rw [Env.base_eq h6]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 512 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r3]
    rfl
  have hbyte : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 21 + BitVec.ofNat 64 (1792 + 8 * q + t)) =
      some (Sym.byteOf (g (msgG q)) t) := by
    intro q hq t ht
    have hk := hA.m.known _ (msg_memH q hq) t ht
    rw [Env.base_eq h6] at hk
    rw [hm.mem 6 (g 21) 5696 h6 _ (by omega)]
    unfold memByte
    rw [show 1792 + 8 * q + t = 1792 + (8 * q + t) by omega, wX_free _ (by omega),
      show 1792 + (8 * q + t) = 1792 + 8 * q + t by omega]
    exact hk
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hsc : ∀ a, scratch st1.data Sm a → a.toNat < locTop m0 - 5704 := fun a h =>
    ((slot_stack hpre hS hSm hB hk0 hrsp).2.2 a h).2
  have eo : (g 21 + BitVec.ofNat 64 2304).toNat = (g 21).toNat + 2304 := toNat_add_ofNat _ _ (by omega)
  have es : (g 21 + BitVec.ofNat 64 1792).toNat = (g 21).toNat + 1792 := toNat_add_ofNat _ _ (by omega)
  have l8 : (g 21 - 8#64).toNat = (g 21).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (n := 8) (by omega)
  refine Eventually.monoR (vcall (Sc := Sm) (B := xm) (l := "memcpy") (o := 2304) (n := 512)
    (P' := fun g d => LP S values ones eq task m0 j (j + 1) g d ∧ (CopyW g d ∧ j + 1 = lastG values task))
    (Pc := fun m => MemcpyPre m ∧ StackOk m Sm ∧ DataRule rt (CopyMem Sm m) m)
    (Qc := fun m m' => UpToScratch Sm MemcpyPost m m' ∧ m'.df = false) hpre hS hSm
    hcpy rfl rfl hA (fun h => h.1.1.1) hm hpc hrsp
    (by omega) (fun q hq => copyW_sub hrdi hrdx hq) ?_ ?_ eX.1 eX.2 ?_) fun st2 h => ⟨_, h⟩
  · intro hstk hdf hmemA
    refine ⟨⟨(slot_stack hpre hS (Sc := 0) (by omega) hB hk0 hrsp).1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, slot_data hpre hS hSm hB hdf hmemA hrsp fun a ha => ?_⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      intro i hi
      rw [addr_add]
      exact (hm.kept_ro hA.wf) _ (hA.wf.mapped 6 (g 21) 5696 h6 (2304 + i) (by omega))
    · show Mapped _ (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hrdx]
      intro i hi
      rw [addr_add]
      exact (hm.kept_ro hA.wf) _ (hA.wf.mapped 6 (g 21) 5696 h6 (1792 + i) (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      unfold NoWrap
      rw [hrdi, hrdx, eo]
      omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      unfold NoWrap
      rw [hrsi, hrdx, es]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      unfold Apart
      rw [hrdi, hrsi, hrdx, eo, es]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      unfold Apart
      rw [hrdi, hrdx, hrsp, eo, l8]
      omega
    · rw [hrdi, hrdx, inRange_iff (by rw [eo]; omega), eo] at ha
      rw [scratch_iff hpre]
      omega
  · rintro m' ⟨⟨⟨dm, ⟨-, -, hso, hsv⟩, hscr⟩, hkept⟩, hdf⟩
    refine ⟨fun a ha => ?_, hkept, fun r hr => hsv.1 r hr, hdf⟩
    rw [hscr a fun h => ha (.inr h)]
    refine hso a fun h => ha (.inl ?_)
    rw [hrdi] at h
    unfold InRange at h ⊢
    rw [hrdx] at h
    omega
  · intro st2 hq hmem2 hdf2 _
    obtain ⟨⟨⟨dm, ⟨-, hbytes, -, -⟩, hscr⟩, hkept⟩, -⟩ := hq
    have hg' : gC [] [] [] env st2.data = g := funext fun _ => rfl
    rw [hg']
    have hB' : Bs S m0 g st2.data := ⟨hdf2, hmem2, hB.loc, hB.ret, hB.got, hB.tab, hB.one⟩
    have hk2 : Kept m0.dmem st2.data.dmem := hk0.trans hkept
    refine ⟨fresh_by hpre.1 (labs_ok hpre) (by omega) hk2 ksB xm_kinds
        (fun r b len hr h => (no_new8 rfl hr h).elim)
        (fun r b len hr h => base_inK hpre hS hB' hA.fixed (c := xm) rfl r hr b len h), ?_, ?_,
      hA.p.1.keep hB' (fun _ _ => rfl) (fun _ _ => rfl), ?_, hlast⟩
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact base_alias hB' (B := xm) rfl
    · intro q hq
      exact base_bounds hpre hS hB' (B := xm) rfl q hq
    · intro q hq t ht
      have hnsc : ¬scratch st1.data Sm (g 21 + BitVec.ofNat 64 (2304 + (8 * q + t))) := fun h => by
        have := hsc _ h
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega
      rw [hscr _ hnsc, show g 21 + BitVec.ofNat 64 (2304 + (8 * q + t)) =
          reg st1.data .rdi + BitVec.ofNat 64 (8 * q + t) by rw [hrdi, addr_add],
        hbytes _ (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; rw [hrdx]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hrsi, addr_add, ← Nat.add_assoc, hbyte q hq t ht, Option.getD_some]

/-- **The exit's `flush`** of the copy: its totals the task's message, to `xf`. -/
theorem xf_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {Sf : Nat} (hF : FlushSpecW C Sf) (hSf : Sf + 5816 ≤ S) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) xm
      (fun g d => LP S values ones eq task m0 j (j + 1) g d ∧ (CopyW g d ∧ j + 1 = lastG values task)) g st) :
    Eventually C.tr (fun st =>
      ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) xf
        (fun g d => Bs S m0 g d ∧ TotX values ones eq task g) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, -, hI⟩, hcp, hlast⟩ := hA.p
  have hf := hA.fixed
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have t21 := hB.loc
  let env := xm.envAt k g st.data
  have h6 : env.regions[6]? = some (g 21, 5696) := rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := []) (jt := jt) wXm ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨r1, r2⟩ := wXm_regs
  have hrsp : rspOf st1.data = g 21 - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r2]
    show env.base 6 + BitVec.ofInt 64 (-8) = _
    rw [Env.base_eq h6, show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
  have hrdi : reg st1.data .rdi = g 21 + BitVec.ofNat 64 2304 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ r1]
    show env.base 6 + BitVec.ofInt 64 2304 = _
    rw [Env.base_eq h6]
    rfl
  have hbyte : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 21 + BitVec.ofNat 64 2304 + BitVec.ofNat 64 (8 * q + t)) =
      some (Sym.byteOf (g (msgG q)) t) := by
    intro q hq t ht
    rw [addr_add, hm.mem 6 (g 21) 5696 h6 _ (by omega)]
    unfold memByte
    rw [wXm_free _ (by omega)]
    exact hcp q hq t ht
  have eo : (g 21 + BitVec.ofNat 64 2304).toNat = (g 21).toNat + 2304 := toNat_add_ofNat _ _ (by omega)
  have l8 : (g 21 - 8#64).toNat = (g 21).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (n := 8) (by omega)
  obtain ⟨hMA, hE⟩ := msg_words hbyte hI hQ.tot hQ.blk (by rw [eo]; omega)
  refine Eventually.monoR (vcall (Sc := Sf) (B := xf) (l := flushLabel)
    (P' := fun g d => Bs S m0 g d ∧ TotX values ones eq task g)
    (Pc := FlushPre Sf eq (msgAt values ones eq task (j + 1)))
    (Qc := FlushPost Sf eq (msgAt values ones eq task (j + 1))) hpre hS hSf
    (hF eq _) rfl rfl hA (fun h => h.1.1.1) hm hpc hrsp (o := 2304) (n := 480) (by omega)
    (fun q hq => flushW_sub hrdi hq) ?_ ?_ eXf.1 eXf.2 ?_) fun st2 h => ⟨_, h⟩
  · intro hstk hdf hmem
    have hk : ∀ a, inp a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha =>
      hmem a (inp_not_wr hpre (by omega) ha)
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hr1 : (rspOf st1.data).toNat = (g 21).toNat - 8 := by rw [hrsp, l8]
    obtain ⟨hnwE, hapE⟩ := splitEq_apart hpre (by omega) (a := g 21 + BitVec.ofNat 64 2304)
      (by rw [eo]; omega) (by rw [eo]; omega)
    obtain ⟨htab, haptab⟩ := TaskPre.flush_tables hpre.1 (by simp) (Sf := Sf) hmem hk1 (by rw [hr1]; omega)
      (by rw [hr1]; omega)
      (a := g 21 + BitVec.ofNat 64 2304) (by rw [eo]; omega) (by rw [eo]; omega)
    refine ⟨hstk, by rw [hrdi]; exact hMA, by rw [hrdi, eo]; omega, msgAt_block_lt hpre.2.2.1 hpre.2.2.2.2.1
      (by rw [hlast]; exact Nat.min_le_right _ _),
      ⟨envW m0 1, by rw [hrdi, ← hQ.e23]; exact hE, (splitEq_keep hpre hk).1, hnwE, by rw [hrdi]; exact hapE,
        fun p ⟨q, hq, hin⟩ hin2 => ?_⟩, ?_, htab, by rw [hrdi]; exact haptab⟩
    · apply inp_not_wr hpre (by omega) ((splitEq_keep hpre hk).2 q p hq hin)
      left
      rw [scratch_iff hpre]
      rw [hrdi, inRange_iff (by rw [eo]; omega), eo] at hin2
      omega
    · refine ⟨by unfold NoWrap; rw [hrdi, eo]; omega, ?_⟩
      unfold Apart
      rw [hrdi, hrsp, eo, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [l8]; omega), l8]
      omega
  · rintro m' ⟨-, hso, hsv, hdf⟩
    refine ⟨by rw [hrdi] at hso; exact hso, hsv.2, hsv.1, by rw [hdf]; exact hm.df.trans hB.df⟩
  · intro st2 hq hmem2 hdf2 _
    obtain ⟨hMA2, -, hsv2, -⟩ := hq
    rw [hrdi] at hMA2
    have low : ∀ i, i < 360 ∨ 372 ≤ i → gC [] [] resX env st2.data i = g i :=
      fun i hi => gC_low (resX_none hi) rfl
    have hB' : Bs S m0 (gC [] [] resX env st2.data) st2.data :=
      ⟨hdf2, hmem2, by rw [low 21 (by omega)]; exact hB.loc,
        by rw [low 22 (by omega), low 21 (by omega)]; exact hB.ret, by rw [low 18 (by omega)]; exact hB.got,
        by rw [low 19 (by omega)]; exact hB.tab, by rw [low 20 (by omega)]; exact hB.one⟩
    have hf' : Fixed m0 48 (gC [] [] resX env st2.data) := hf.of_low fun i hi => low i (by omega)
    have hk2 : Kept m0.dmem st2.data.dmem := hA.kept.trans ((hm.kept_ro hA.wf).trans hsv2.2)
    refine ⟨fresh_by hpre.1 (labs_ok hpre) (by omega) hk2 ksB xf_kinds
        (fun r b len hr h => (no_new8 rfl hr h).elim)
        (fun r b len hr h => base_inK hpre hS hB' hf' (c := xf) rfl r hr b len h), ?_, ?_, hB', fun i hi => ?_⟩
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact base_alias hB' (B := xf) rfl
    · intro q hq
      exact base_bounds hpre hS hB' (B := xf) rfl q hq
    · have ea : g 21 + BitVec.ofNat 64 (2688 + 8 * i) =
          g 21 + BitVec.ofNat 64 2304 + BitVec.ofNat 64 384 + BitVec.ofNat 64 (24 * (i / 3) + 8 * (i % 3)) := by
        rw [addr_add, addr_add, show 2304 + (384 + (24 * (i / 3) + 8 * (i % 3))) = 2688 + 8 * i by omega]
      rw [gC_res (resX_find i hi), Env.base_eq h6, ea]
      have := word_of_esAt hMA2.2.1 (e := i / 3) (c := i % 3) (by simp; omega) (by omega)
      simp only [off] at this
      rw [this, List.getElem_ofFn, messageTask_eq, ← hlast]
      rfl

/-- **The store and the return**: the totals at the result, the contract's return. -/
theorem ret_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) xf
      (fun g d => Bs S m0 g d ∧ TotX values ones eq task g) g st) :
    Eventually C.tr (Done S values ones eq task m0) st := by
  obtain ⟨hB, hT⟩ := hA.p
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1) (cuts := []) (jt := jt) wXf ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exitX
  have hww : writesWithin wXf.S0 (dirtyB ++ [(1, 0, 96)]) = true := by
    have hok := exitX
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hmem : SameOutside m0.dmem st'.data.dmem (Wr S m0) :=
    hB.mem.trans (hm.sameOutside_within hA.wf hww) |>.mono fun a h =>
      h.elim id fun h => lim_wr hpre hS rfl hB hA.fixed (by decide) h
  have b1 : (xf.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 96) := by
    have e : (xf.envAt k g st.data).regions[1]? = some (g Reg64.rdi.idx, 96) := rfl
    rw [e, hA.fixed.regs]
  have hnw : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64 := (hpre.1.2.2.2.2.2.2.1 _ (List.mem_singleton_self _)).2.1
  refine .done _ ⟨h1, h2, hm.df.trans hB.df, h3, hmem.mono fun a h => h.elim .inr .inl, ?_⟩
  refine ⟨by unfold NoWrap; simp only [List.length_ofFn]; omega, fun i hi => ?_⟩
  rw [flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length] at hi
  simp only [List.length_ofFn] at hi
  have hb := ProverAsm.Bus.X64.word_at hm b1 (off := 8 * (i / 8)) (by omega)
    (fun t ht => storeX (i / 8) (by omega) t ht) (i % 8) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  rw [hb]
  have he : i = 24 * (i / 24) + (8 * (i % 24 / 8) + i % 8) := by omega
  have key := inBytes_getElem? (List.ofFn (Vertical.messageTask values ones eq task))
    (e := i / 24) (k := i % 24 / 8) (t := i % 8) (by simp; omega) (by omega) (by omega)
  rw [← he, List.getElem?_eq_getElem hi, Option.some.injEq] at key
  refine congrArg some (Eq.trans ?_ key.symm)
  have hv := hT (i / 8) (by omega)
  have e1 : i / 8 / 3 = i / 24 := by omega
  have e2 : i / 8 % 3 = i % 24 / 8 := by omega
  simp only [e1, e2] at hv
  show Sym.byteOf (g (360 + i / 8)) (i % 8) = _
  rw [hv, lwk_eq (by omega)]
  simp only [List.getElem_ofFn]

/-- **The exit**: from `ex`, the contract's return. -/
theorem x_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 5816 ≤ S) {Sf : Nat} (hF : FlushSpecW C Sf)
    (hSf : Sf + 5816 ≤ S) {j : Nat} {st : MachineState}
    (hA : AtL k S values ones eq task m0 ex j (j + 1) (fun _ => j + 1 = lastG values task) st) :
    Eventually C.tr (Done S values ones eq task m0) st := by
  obtain ⟨g, hA⟩ := hA
  exact Eventually.bindR (xm_step hp hpre hS hcpy hSm hA) fun st1 ⟨g1, h1⟩ =>
    Eventually.bindR (xf_step hp hpre hS hF hSf h1) fun st2 ⟨g2, h2⟩ => ret_step hp hpre hS h2

end

end

end ProverAsm.Bus.X64.Products.VMessage
