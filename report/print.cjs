// Optional regeneration. Install Playwright separately and provide local Chrome.
const {chromium}=require("playwright"),path=require("node:path"),url=require("node:url");
(async()=>{
 const br=await chromium.launch({channel:"chrome",headless:true});
 try {
   for (const suffix of ["","-ZH"]) {
     const p=await br.newPage();
     const base=path.join(__dirname,"Goldbach-Machine-Lab"+suffix);
     await p.emulateMedia({media:"print"});
     await p.goto(url.pathToFileURL(base+".html").href);
     await p.evaluate(()=>document.fonts.ready);
     const margins=await p.evaluate(()=>[...document.querySelectorAll("article")].map(a=>{
       const b=a.querySelector("footer").getBoundingClientRect();
       return Math.floor(b.top-a.querySelector(".content").getBoundingClientRect().bottom);
     }));
     console.log(suffix||"EN",margins);
     if (margins.length!==8 || Math.min(...margins)<8) throw Error("Page content overflow");
     await p.pdf({path:base+".pdf",preferCSSPageSize:true,printBackground:true,tagged:true});
     await p.close();
   }
 }finally{await br.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
