module

public import ProverAsm.Runtime.X64.DispSite.End

/-!
# A dispatch site in a function that is placed but for one directive (x86-64)

`site_visits` asks for the whole function of the site, and its checks (`SiteC.Ok`) are of this code. `SiteC.on f`: the same site in the code `f`. **`site_visits_on`**: the site runs the same where `f` is placed, if the checks hold for `f`. What is said of the site (`Pt`, `JobAt`, `AtOpen`, `JoinAt`, `SiteEnd`) does not name the code.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- The site in the code `f`. -/
@[expose] public def SiteC.on (C : SiteC) (f : List Directive) : SiteC := { C with code := f }

public section

/-- **The checks for the code `f`**, from those of the site: only these name the code. -/
theorem SiteC.Ok.on {C : SiteC} (h : C.Ok) {f : List Directive} (pub : (C.on f).pubOk = true)
    (opn : Open.check C.cert (C.on f).fins f (C.on f).hd 60 C.openI (Open.openSt C.pO C.pslot.toList C.cert) = true) (fixed : (C.on f).fins.fixed C.cert = true) (fin : (C.on f).finOk = true)
    (chk : Quiet.check C.pR C.slots (C.on f).wcode C.out (Quiet.start C.known) = true) (wait : (C.on f).waitOk = true) (last : Quiet.isInstr (C.on f).wcode[C.out - 1]? = true) (rel : (C.on f).relOk = true) : (C.on f).Ok where
  pub := pub
  opn := opn
  fixed := fixed
  fin := fin
  chk := chk
  wait := wait
  last := last
  rel := rel
  cert := h.cert
  rd := h.rd
  slots := h.slots
  frW := h.frW
  relW := h.relW
  env := h.env
  pos := h.pos
  size := h.size
  waits := h.waits
  lslot := h.lslot

section
variable [Host] {C : SiteC} {f : List Directive} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat}

/-- **`site_visits` where `f` is placed.** -/
theorem site_visits_on (hC : (C.on f).Ok) (hp : NativeRustcX64.Placed f k) {s : MachineState} (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs) (hpc : s.pc = Host.addrOf (k + C.start)) (hrsp : rspOf s.data = F) (hdf : s.data.df = false)
    (hbud : rt.budget ≤ Sd + drainFrame) {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Wr : BitVec 64 → Prop} {stop : MachineState → Prop} (hst : StopsOk stop)
    (hJ : JobAt C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun o ↦ AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s.data o ∧
      Eventually (step1 Host.exe) (fun w ↦ stop w ∨ JoinAt C k rt T pool wp sc F l σ Sd job J eff Wr s.data o w ∧
        Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteEnd C k rt T pool wp cell sc F Sd l σ job J eff Wr s.data σ1 l1 st) w) o) s := by
  have P' : Pt (C.on f) rt S σ0 T pool wp cell sc mE F Sd l σ s.data rs := { P with }
  have hJ' : JobAt (C.on f) rt S σ0 T pool wp cell sc mE F Sd l σ job J R W eff Wr stop s.data := { hJ with byte := fun q hq ↦ { hJ.byte q hq with } }
  exact (site_visits hC hp P' hpc hrsp hdf hbud hst hJ').mono fun _ ⟨O, h⟩ ↦ ⟨{ O with pub := { O.pub with } }, h.mono fun _ h ↦ h.imp_right fun ⟨⟨m, W, hg⟩, h⟩ ↦
    ⟨⟨m, { W with }, hg⟩, h.mono fun _ ⟨σ1, l1, E⟩ ↦ ⟨σ1, l1, { E with }⟩⟩⟩

end

end

end ProverAsm.Runtime.X64.DispSite

#guard_axioms ProverAsm.Runtime.X64.DispSite.site_visits_on
